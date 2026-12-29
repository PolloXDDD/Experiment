import Machines

/- A positive control for the finite-pool method. Even branching machines
   with a fixed time budget cannot inspect an arbitrarily distant cell. -/
namespace Clocked.Prefix

-- With k steps left, a common prefix of k cells hides the two suffixes.
theorem same_run (code : List Row) (k state : Nat) (left common xs ys : List Symbol)
    (h : k ≤ common.length) :
    run code k state ⟨left, common ++ xs⟩ = run code k state ⟨left, common ++ ys⟩ := by
  induction k generalizing state left common with
  | zero => rfl
  | succ k ih =>
    cases common with
    | nil => simp at h
    | cons c cs =>
      have hk : k ≤ cs.length := by simpa using h
      simp only [run, List.cons_append, Tape.read, List.headD_cons]
      cases code[state]? with
      | none => rfl
      | some row =>
        apply congrArg (List.any (row.actions c))
        funext a
        cases a with
        | accept | reject => rfl
        | step s direction q =>
          cases direction with
          | right => exact ih q (s :: left) cs hk
          | stay => exact ih q left (s :: cs) (by simp; omega)
          | left => exact ih q left.tail (left.headD none :: s :: cs) (by simp; omega)

def probe (k : Nat) (b : Bool) : Word := List.replicate k false ++ [b]

theorem indistinguishable (m : Machine) (k : Nat) (h : m.clock (probe k false) ≤ k) :
    eval m (probe k false) = eval m (probe k true) := by
  have eq : m.clock (probe k true) = m.clock (probe k false) := by
    simp [Machine.clock, probe]
  unfold eval
  rw [eq]
  simpa only [probe, Tape.start, List.map_append, List.map_replicate,
    List.map_cons, List.map_nil] using
    same_run m.code (m.clock (probe k false)) 0 [] (List.replicate k (some false))
      [some false] [some true] (by simpa using h)

-- This single-state deterministic machine accepts as soon as it sees a one.
def scan : Deterministic :=
  ⟨⟨[⟨[], [.step none .right 0], [.accept]⟩], 0, 1⟩, by decide⟩

theorem scan_run (k : Nat) (b : Bool) (l : List Symbol) :
    run scan.val.code (k + 2) 0 ⟨l, (probe k b).map some⟩ = b := by
  induction k generalizing l with
  | zero => cases b <;> rfl
  | succ k ih =>
    rw [run]
    simpa [probe, List.replicate_succ, scan, Row.actions, Tape.read, Tape.writeMove]
      using ih (none :: l)

theorem scan_bit (k : Nat) (b : Bool) : evalD scan (probe k b) = b := by
  have h : scan.val.clock (probe k b) = k + 2 := by simp [Machine.clock, scan, probe]
  unfold evalD eval
  rw [h]
  exact scan_run k b []

theorem mismatch (m : Machine) (k : Nat) (h : m.clock (probe k false) ≤ k) :
    ∃ w, eval m w ≠ evalD scan w := by
  have eq := indistinguishable m k h
  by_cases e : eval m (probe k false) = false
  · exact ⟨probe k true, by rw [← eq, e, scan_bit]; decide⟩
  · exact ⟨probe k false, by rw [scan_bit]; exact e⟩

-- This specific obstruction applies exactly to clocks of degree zero.
theorem too_short_iff (m : Machine) :
    (∃ k, m.clock (probe k false) ≤ k) ↔ m.degree = 0 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases hd : m.degree = 0
    · exact hd
    have hp := Nat.pow_le_pow_right (n := k + 2) (by omega) (i := 1)
      (j := m.degree) (by omega)
    rw [Nat.pow_one] at hp
    have h := Nat.le_mul_of_pos_left ((k + 2) ^ m.degree)
      (Nat.succ_pos m.coefficient)
    simp only [Machine.clock, probe, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil] at hk
    have impossible : k + 2 ≤ k := Nat.le_trans hp (Nat.le_trans h hk)
    omega
  · intro hd
    exact ⟨m.coefficient + 1, by simp [Machine.clock, hd]⟩

abbrev Constant := {m : Machine // m.degree = 0}
def evalC (m : Constant) : Language := eval m.val

-- All constant-clock opponents, even nondeterministic ones, miss one probe.
theorem misses (m : Constant) : ∃ w, evalC m w ≠ evalD scan w :=
  mismatch m.val (m.val.coefficient + 1) (by simp [Machine.clock, m.property])

-- The abstract theorem really gives a strict separation for this restriction.
theorem constant_vs_NP : FinitePool.image evalC ≠ NP := by
  apply (FinitePool.separation_iff evalC eval (fun _ ⟨m, h⟩ => ⟨m.val, h⟩)).mpr
  refine ⟨[scan.val], fun tests => ?_⟩
  obtain ⟨words, win⟩ := FinitePool.collect (xs := tests)
    (p := fun m w => evalC m w ≠ evalD scan w) (fun m _ => misses m)
  exact ⟨words, scan.val, List.mem_singleton_self _, win⟩

-- The same separating language already belongs to P.
theorem scan_in_P : P (evalD scan) := ⟨scan, rfl⟩
end Clocked.Prefix
