import Arithmetic

/- This diagonal argument succeeds against each bounded family. The
   pointwise limit also defeats the nondeterministic machines. -/
namespace Clocked

def diagonal (w : Word) : Bool := !(eval (decode w) w)

theorem diagonal_outside_NP : ¬ NP diagonal := by
  rintro ⟨m, eq⟩
  have self := congrFun eq (encode m)
  simp [diagonal] at self

-- A single linear-clock machine differs from every machine with a short code.
-- The cutoff changes the finite transition table.
theorem bounded_diagonal (d : Nat) :
    ∃ a : Deterministic, ∀ m : Machine, (encode m).length ≤ d →
      evalD a (encode m) ≠ eval m (encode m) := by
  refine ⟨Lookup.cutoff d diagonal, fun m hm => ?_⟩
  simp [Lookup.eval_cutoff, hm, diagonal]

theorem limit_outside :
    ∃ f : Language, ¬ NP f ∧ ∃ seq : Nat → Deterministic,
      ∀ w : Word, ∀ d ≥ w.length, evalD (seq d) w = f w := by
  refine ⟨diagonal, diagonal_outside_NP, fun d => Lookup.cutoff d diagonal, ?_⟩
  intro w d h
  simp [Lookup.eval_cutoff, h]

namespace Arithmetic

theorem length_le_index (w : Word) : w.length ≤ index w := by
  induction w with
  | nil => decide
  | cons b w ih => rw [List.length_cons, index]; omega

-- Malformed descriptions on the deterministic side use decodeD's fallback.
-- This version needs no choice principle to produce a passing finite stage.
def opposite (w : Word) : Bool := !(evalD (decodeD w) w)

theorem explicit_stage (n : Nat) :
    Test (index (encode (Lookup.cutoff n opposite).val) + 1) n n := by
  refine ⟨_, Nat.lt_succ_self _, fun i hi => ⟨i, hi, ?_⟩⟩
  have hw := length_le_index (word i)
  rw [index_word] at hw
  simp only [candidate, word_index, decode_encode]
  change opponent i i ≠ evalD (Lookup.cutoff n opposite) (word i)
  rw [Lookup.eval_cutoff, if_pos (by omega)]
  simp [opponent, opposite]

end Arithmetic
end Clocked
