import Encoding
import FiniteTests
import Lookup

/- A purely numerical form of the separation problem in the clocked model.
   Every single test is decidable. The quantifiers over test sizes are unbounded. -/
namespace Clocked.Arithmetic
open FiniteTests

def opponent (i t : Nat) : Bool := evalD (decodeD (word i)) (word t)
def candidate (j t : Nat) : Bool := eval (decode (word j)) (word t)
abbrev Test := Window opponent candidate

-- A stream match on every numerical observation is a language match.
theorem represented_iff (j : Nat) :
    represented opponent (candidate j) ↔ P (eval (decode (word j))) := by
  constructor
  · rintro ⟨i, same⟩
    refine ⟨decodeD (word i), ?_⟩
    funext w
    simpa only [opponent, candidate, word_index] using congrFun same (index w)
  · rintro ⟨d, same⟩
    refine ⟨index (encode d.val), ?_⟩
    funext t
    simp only [opponent, candidate, word_index, decodeD_encode, same]

theorem missing_iff : P ≠ NP ↔ ∃ j, ¬ represented opponent (candidate j) := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro none
    apply ne
    funext L
    apply propext
    refine ⟨inclusion L, ?_⟩
    rintro ⟨m, rfl⟩
    have yes := (represented_iff (index (encode m))).mp
      (Classical.byContradiction fun miss => none ⟨_, miss⟩)
    simpa only [word_index, decode_encode] using yes
  · rintro ⟨j, miss⟩ eq
    apply miss
    apply (represented_iff j).mpr
    rw [eq]
    exact ⟨_, rfl⟩

-- A single number bounds the descriptions. No particular machine is named.
theorem separation_iff : P ≠ NP ↔ ∃ b, ∀ n, ∃ m, Test b n m := by
  rw [missing_iff]
  constructor
  · rintro ⟨j, miss⟩
    exact ⟨j + 1, (bounded_iff opponent candidate _).mpr ⟨j, Nat.lt_succ_self j, miss⟩⟩
  · rintro ⟨b, h⟩
    obtain ⟨j, _, miss⟩ := (bounded_iff opponent candidate b).mp h
    exact ⟨j, miss⟩

-- The first 2^(d+1) - 1 words have length at most d.
theorem bits_iff : P ≠ NP ↔ ∃ d, ∀ n, ∃ m, Test (2 ^ (d + 1) - 1) n m := by
  constructor
  · intro ne
    obtain ⟨j, miss⟩ := missing_iff.mp ne
    have h := (index_bounds (word j)).2
    rw [index_word] at h
    exact ⟨(word j).length, (bounded_iff opponent candidate _).mpr ⟨j, by omega, miss⟩⟩
  · rintro ⟨d, h⟩
    exact separation_iff.mpr ⟨_, h⟩

-- Each bounded stage can be passed, even using a deterministic candidate.
theorem finite_stage (n : Nat) : ∃ b m, Test b n m := by
  let tests := (List.range n).map (fun i => decodeD (word i))
  obtain ⟨d, _, x, hx, wins⟩ := Lookup.moving_pool tests
  have eq : x = d.val := List.mem_singleton.mp hx
  subst x
  let j := index (encode d.val)
  have h : ∀ i < n, ∃ t, opponent i t ≠ candidate j t := by
    intro i hi
    obtain ⟨w, _, diff⟩ := wins (decodeD (word i))
      (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact ⟨index w, by simpa only [opponent, candidate, j, word_index, decode_encode] using diff⟩
  obtain ⟨m, hm⟩ := bound h
  exact ⟨j + 1, m, j, Nat.lt_succ_self j, hm⟩

theorem no_fixed_inputs (b m : Nat) : ∃ n, ¬ Test b n m := by
  apply no_fixed_window opponent candidate _ b m
  intro f count
  let ws := (List.range count).map word
  let d := Lookup.cutoff (Lookup.maxLength ws) (fun w => f (index w))
  refine ⟨index (encode d.val), fun t ht => ?_⟩
  have hw : word t ∈ ws := List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩
  simp only [opponent, word_index, decodeD_encode, d, Lookup.eval_cutoff,
    if_pos (Lookup.length_le hw), index_word]

end Clocked.Arithmetic
