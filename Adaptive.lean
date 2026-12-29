import TwoWords
import FixedInputs

/- If we can choose the words after the opponents, two suffice for every
   positive list size. For at least two opponents, one word is impossible. -/
namespace Clocked.Adaptive

-- Pigeonhole principle, in a form that allows repeated values.
theorem collision {Y : Type} (ys : List Y) (n : Nat) (size : ys.length ≤ n)
    (f : Nat → Y) (inside : ∀ i ≤ n, f i ∈ ys) :
    ∃ i ≤ n, ∃ j ≤ n, i ≠ j ∧ f i = f j := by
  classical
  let back (y : Y) := if h : ∃ i ≤ n, f i = y then Classical.choose h else 0
  obtain ⟨i, hi, miss⟩ := Patterns.missing (ys.map back) n (by simpa using size)
  have hit : ∃ j ≤ n, f j = f i := ⟨i, hi, rfl⟩
  have good : back (f i) ≤ n ∧ f (back (f i)) = f i := by
    simp only [back, dif_pos hit]
    exact Classical.choose_spec hit
  exact ⟨i, hi, back (f i), good.1, fun eq =>
    miss (List.mem_map.mpr ⟨f i, inside i hi, eq.symm⟩), good.2.symm⟩

def vectors (k : Nat) := (List.range (2 ^ k)).map (Patterns.pattern k)

theorem vector_in {w : Word} {k : Nat} (h : w.length = k) : w ∈ vectors k := by
  have limits := index_bounds w
  rw [h, Nat.pow_succ] at limits
  apply List.mem_map.mpr
  refine ⟨index w - (2 ^ k - 1), List.mem_range.mpr (by omega), ?_⟩
  unfold Patterns.pattern
  rw [show 2 ^ k - 1 + (index w - (2 ^ k - 1)) = index w by omega, word_index]

theorem differing_bit (x y : Word) (len : x.length = y.length) (ne : x ≠ y) :
    ∃ i < x.length, x[i]?.getD false ≠ y[i]?.getD false := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply List.ext_getElem len
  intro i hx hy
  exact Classical.byContradiction fun diff =>
    none ⟨i, hx, by simpa [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy] using diff⟩

-- The candidates read the n+1 coordinates of a word of length n+1.
def projection (n i : Nat) : Deterministic :=
  Lookup.cutoff (n + 1) (fun w => w[i]?.getD false)

def pool (n : Nat) : List Machine :=
  (List.range (n + 1)).map (fun i => (projection n i).val)

theorem finds_pair (n : Nat) (ts : List Deterministic) (h : ts.length ≤ n) :
    ∃ m ∈ pool n, Profiles.Pair evalD (eval m) ts := by
  let input := Patterns.pattern (n + 1)
  let f := fun i => Profiles.answers evalD ts (input i)
  have count : (vectors ts.length).length ≤ 2 ^ n := by
    simpa [vectors] using Nat.pow_le_pow_right (n := 2) (by decide) h
  obtain ⟨i, hi, j, hj, ne, same⟩ := collision (vectors ts.length) (2 ^ n) count f
    (fun i _ => vector_in (by simp [f, Profiles.answers]))
  have len {k : Nat} (hk : k ≤ 2 ^ n) : (input k).length = n + 1 := by
    apply Patterns.pattern_length
    have pos := Nat.one_le_two_pow (n := n)
    rw [Nat.pow_succ]
    omega
  have diff : input i ≠ input j := by
    intro eq
    have e := congrArg index eq
    simp only [input, Patterns.pattern, index_word] at e
    omega
  obtain ⟨s, hs, bit⟩ := differing_bit _ _ ((len hi).trans (len hj).symm) diff
  rw [len hi] at hs
  refine ⟨(projection n s).val, List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩,
    input i, input j, List.map_inj_left.mp same, ?_⟩
  change evalD (projection n s) (input i) ≠ evalD (projection n s) (input j)
  simpa only [projection, Lookup.eval_cutoff, len hi, len hj, if_pos (Nat.le_refl _)] using bit

theorem two_suffice (n : Nat) :
    (pool n).length = n + 1 ∧ (∀ m ∈ pool n, m.deterministic) ∧
      ∀ ts : List Deterministic, ts.length ≤ n → ∃ ws, ws.length = 2 ∧ Passes (pool n) ts ws := by
  refine ⟨by simp [pool], ?_, fun ts h => pair_pass (finds_pair n ts h)⟩
  intro m hm
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
  exact (projection n i).property

def constant : Bool → Deterministic
  | false => ⟨⟨[], 0, 0⟩, by decide⟩
  | true => ⟨⟨[⟨[.accept], [.accept], [.accept]⟩], 0, 0⟩, by decide⟩

theorem constant_correct (b : Bool) (w : Word) : evalD (constant b) w = b := by
  cases b with
  | false => rfl
  | true =>
    cases w with
    | nil => rfl
    | cons bit w => cases bit <;> rfl

-- On a single word the two constant opponents already realize every answer.
theorem one_impossible (p : List Machine) (ws : List Word) (size : ws.length ≤ 1) :
    ¬ Passes p [constant false, constant true] ws := by
  rintro ⟨m, _, win⟩
  cases ws with
  | nil =>
    obtain ⟨w, hw, _⟩ := win (constant false) (by simp)
    simp at hw
  | cons w tail =>
    have empty : tail = [] := by simpa using size
    subst tail
    have inside : constant (eval m w) ∈ [constant false, constant true] := by
      cases eval m w <;> simp
    obtain ⟨u, hu, ne⟩ := win _ inside
    rw [List.mem_singleton.mp hu] at ne
    exact ne (constant_correct _ _)

def CanWin (b n r : Nat) : Prop :=
  ∃ p : List Machine, p.length ≤ b ∧ ∀ ts : List Deterministic, ts.length ≤ n →
    ∃ ws : List Word, ws.length ≤ r ∧ Passes p ts ws

theorem need_two {b n r : Nat} (two : 2 ≤ n) (h : CanWin b n r) : 2 ≤ r := by
  obtain ⟨p, _, win⟩ := h
  obtain ⟨ws, le, pass⟩ := win [constant false, constant true] two
  exact Nat.le_of_not_lt fun small => one_impossible p ws (by omega) pass

theorem extra_iff {b n r : Nat} (two : 2 ≤ n) (extra : n < b) :
    CanWin b n r ↔ 2 ≤ r := by
  refine ⟨need_two two, fun enough => ?_⟩
  obtain ⟨size, _, win⟩ := two_suffice n
  refine ⟨pool n, by omega, fun ts h => ?_⟩
  obtain ⟨ws, len, pass⟩ := win ts h
  exact ⟨ws, by omega, pass⟩

-- With no extra candidate, a win would give the original separation.
theorem tight_implies_separation {b n r : Nat} (small : b ≤ n) (h : CanWin b n r) :
    P ≠ NP := by
  obtain ⟨p, size, win⟩ := h
  have unbounded : Threshold.Wins n p := by
    intro ts le
    obtain ⟨ws, _, pass⟩ := win ts le
    exact ⟨ws, pass⟩
  obtain ⟨m, _, miss⟩ := Threshold.survivor (Nat.le_trans size small) unbounded
  exact fun eq => miss (eq.symm ▸ show NP (eval m) from ⟨m, rfl⟩)

-- One word per opponent always suffices for any winning comparison.
theorem shorten {p : List Machine} {ts : List Deterministic} {ws : List Word}
    (pass : Passes p ts ws) : ∃ us : List Word, us.length = ts.length ∧ Passes p ts us := by
  obtain ⟨m, hm, win⟩ := pass
  let pick (t : {t // t ∈ ts}) := Classical.choose (win t.val t.property)
  refine ⟨ts.attach.map pick, by simp, m, hm, fun t ht => ?_⟩
  let x : {t // t ∈ ts} := ⟨t, ht⟩
  exact ⟨pick x, List.mem_map.mpr ⟨x, List.mem_attach _ _, rfl⟩,
    (Classical.choose_spec (win t ht)).2⟩

theorem tight_iff {b n r : Nat} (pos : 0 < b) (small : b ≤ n) (enough : n ≤ r) :
    CanWin b n r ↔ P ≠ NP := by
  refine ⟨tight_implies_separation small, fun ne => ?_⟩
  obtain ⟨pool, win⟩ := Clocked.separation_iff.mp ne
  obtain ⟨m, _, miss⟩ := (FinitePool.pool_iff evalD eval pool).mp win
  refine ⟨[m], pos, fun ts le => ?_⟩
  obtain ⟨_, pass⟩ := (FinitePool.pool_iff evalD eval [m]).mpr
    ⟨m, List.mem_singleton_self m, miss⟩ ts
  obtain ⟨ws, len, good⟩ := shorten pass
  exact ⟨ws, by omega, good⟩

end Clocked.Adaptive
