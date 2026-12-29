import Machines

/- Two observations can distinguish a target from a whole finite list
   whenever its answer is not determined by the list's answer vector. -/
namespace Profiles
universe u v w
variable {X : Type u} {Y : Type v} {I : Type w}

-- A Boolean function factors through a summary exactly when it is
-- constant on the fibers of that summary.
theorem factor (summary : X → Y) (L : X → Bool) :
    (∃ g : Y → Bool, ∀ x, g (summary x) = L x) ↔
    ∀ x y, summary x = summary y → L x = L y := by
  classical
  constructor
  · rintro ⟨g, h⟩ x y eq
    exact (h x).symm.trans ((congrArg g eq).trans (h y))
  · intro constant
    refine ⟨fun z => decide (∃ x, summary x = z ∧ L x = true), ?_⟩
    intro y
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun ⟨x, e, h⟩ => (constant x y e).symm.trans h, fun h => ⟨y, rfl, h⟩⟩

variable (test : I → X → Bool)

def answers (ts : List I) (x : X) := ts.map fun t => test t x

def Combined (L : X → Bool) : Prop :=
  ∃ ts : List I, ∃ g : List Bool → Bool, ∀ x, g (answers test ts x) = L x

def Pair (L : X → Bool) (ts : List I) : Prop :=
  ∃ x y, (∀ t ∈ ts, test t x = test t y) ∧ L x ≠ L y

theorem two_points (L : X → Bool) : ¬ Combined test L ↔ ∀ ts, Pair test L ts := by
  constructor
  · intro miss ts
    apply Classical.byContradiction
    intro none
    apply miss
    refine ⟨ts, (factor _ L).mpr ?_⟩
    intro x y eq
    exact Classical.byContradiction fun diff => none ⟨x, y, List.map_inj_left.mp eq, diff⟩
  · rintro pairs ⟨ts, g, hg⟩
    obtain ⟨x, y, same, diff⟩ := pairs ts
    exact diff ((factor _ L).mp ⟨g, hg⟩ x y (List.map_congr_left same))

-- A fixed finite pool may pick a different candidate against different tests.
theorem common_survivor {M : Type} (B : M → X → Bool) (pool : List M) :
    (∀ ts, ∃ m ∈ pool, Pair test (B m) ts) ↔
    ∃ m ∈ pool, ¬ Combined test (B m) := by
  constructor
  · intro h
    have all : ∀ batches : List (List I), ∃ m ∈ pool, ∀ ts ∈ batches, Pair test (B m) ts := by
      intro batches
      obtain ⟨m, hm, x, y, same, diff⟩ := h batches.flatten
      exact ⟨m, hm, fun ts ht => ⟨x, y,
        fun t hmem => same t (List.mem_flatten.mpr ⟨ts, ht, hmem⟩), diff⟩⟩
    obtain ⟨m, hm, hp⟩ := FinitePool.compact (p := fun m ts => Pair test (B m) ts) all
    exact ⟨m, hm, (two_points test _).mpr hp⟩
  · rintro ⟨m, hm, miss⟩ ts
    exact ⟨m, hm, (two_points test _).mp miss ts⟩

end Profiles

namespace Clocked

def PairGoal : Prop :=
  ∃ pool : List Machine, ∀ ts : List Deterministic, ∃ m ∈ pool, Profiles.Pair evalD (eval m) ts

theorem pair_pass {pool : List Machine} {ts : List Deterministic}
    (h : ∃ m ∈ pool, Profiles.Pair evalD (eval m) ts) :
    ∃ ws, ws.length = 2 ∧ Passes pool ts ws := by
  obtain ⟨m, hm, x, y, same, diff⟩ := h
  refine ⟨[x, y], rfl, m, hm, fun t ht => ?_⟩
  by_cases hx : evalD t x = eval m x
  · exact ⟨y, by simp, fun hy => diff (hx.symm.trans ((same t ht).trans hy))⟩
  · exact ⟨x, by simp, hx⟩

-- This implication requires no closure assumption.
theorem pairs_suffice (pairs : PairGoal) : P ≠ NP := by
  obtain ⟨pool, h⟩ := pairs
  apply separation_iff.mpr
  refine ⟨pool, fun ts => ?_⟩
  obtain ⟨ws, _, win⟩ := pair_pass (h ts)
  exact ⟨ws, win⟩

-- The converse here has an explicit premise. Compiling finite Boolean
-- combinations into a single clocked machine is outside this lemma.
theorem pairs_iff_of_closed (closed : ∀ L, Profiles.Combined evalD L → P L) :
    P ≠ NP ↔ PairGoal := by
  refine ⟨fun ne => ?_, pairs_suffice⟩
  obtain ⟨pool, win⟩ := separation_iff.mp ne
  obtain ⟨m, hm, miss⟩ := (FinitePool.pool_iff evalD eval pool).mp win
  exact ⟨pool, (Profiles.common_survivor evalD eval pool).mpr
    ⟨m, hm, fun combo => miss (closed _ combo)⟩⟩

end Clocked
