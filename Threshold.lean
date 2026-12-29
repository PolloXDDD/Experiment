import Patterns

/- A sharp boundary for the finite-pool argument. The list length is bounded,
   but each opponent may still have an arbitrarily large program and clock. -/
namespace Clocked.Threshold

def Wins (n : Nat) (pool : List Machine) : Prop :=
  ∀ tests : List Deterministic, tests.length ≤ n → ∃ inputs, Passes pool tests inputs

-- One deterministic match per candidate defeats a pool of size at most n.
theorem survivor {n : Nat} {pool : List Machine}
    (small : pool.length ≤ n) (win : Wins n pool) :
    ∃ m ∈ pool, ¬ P (eval m) := by
  apply Classical.byContradiction
  intro none
  have covered (m : {m // m ∈ pool}) : P (eval m.val) :=
    Classical.byContradiction fun miss => none ⟨m.val, m.property, miss⟩
  let pick (m : {m // m ∈ pool}) := Classical.choose (covered m)
  obtain ⟨_, m, hm, beats⟩ := win (pool.attach.map pick) (by simpa using small)
  let x : {m // m ∈ pool} := ⟨m, hm⟩
  obtain ⟨w, _, diff⟩ := beats (pick x) (List.mem_map.mpr ⟨x, List.mem_attach _ _, rfl⟩)
  exact diff (congrFun (Classical.choose_spec (covered x)) w)

-- At equal capacity the problem is exactly P versus NP, for every n > 0.
theorem equal_size_iff (n : Nat) (pos : 0 < n) :
    P ≠ NP ↔ ∃ pool, pool.length ≤ n ∧ Wins n pool := by
  constructor
  · intro ne
    obtain ⟨p, h⟩ := Clocked.separation_iff.mp ne
    obtain ⟨m, _, miss⟩ := (FinitePool.pool_iff evalD eval p).mp h
    refine ⟨[m], pos, ?_⟩
    exact fun tests _ => (FinitePool.pool_iff evalD eval [m]).mpr
      ⟨m, List.mem_singleton_self m, miss⟩ tests
  · rintro ⟨p, small, win⟩ eq
    obtain ⟨m, _, miss⟩ := survivor small win
    exact miss (eq.symm ▸ show NP (eval m) from ⟨m, rfl⟩)

-- One extra candidate suffices unconditionally. All candidates can be
-- deterministic and the same r words work against every opponent list.
theorem one_extra (n r : Nat) (capacity : n < 2 ^ r) :
    ∃ pool : List Machine, pool.length = n + 1 ∧
      (∀ m ∈ pool, m.deterministic) ∧
      ∀ tests : List Deterministic, tests.length ≤ n →
        Passes pool tests (Patterns.probes r) := by
  refine ⟨(Patterns.pool n r).map Subtype.val, by simp [Patterns.pool], ?_, ?_⟩
  · intro m hm
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hm
    exact d.property
  · intro tests h
    obtain ⟨d, hd, win⟩ := Patterns.wins capacity (tests.map evalD) (by simpa using h)
    refine ⟨d.val, List.mem_map.mpr ⟨d, hd, rfl⟩, fun t ht => ?_⟩
    exact win (evalD t) (List.mem_map.mpr ⟨t, ht, rfl⟩)

theorem logarithmic (n : Nat) (pos : 0 < n) :
    ∃ pool : List Machine, pool.length = n + 1 ∧
      (∀ m ∈ pool, m.deterministic) ∧
      ∀ tests : List Deterministic, tests.length ≤ n →
        Passes pool tests (Patterns.probes (n.log2 + 1)) := by
  have cap : n < 2 ^ (n.log2 + 1) := (Nat.log2_lt (Nat.ne_of_gt pos)).mp (Nat.lt_succ_self _)
  exact one_extra n _ cap

end Clocked.Threshold
