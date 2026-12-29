/- An enumeration is a sequence of observable objects. The outputs can
   have any type. For languages, observations are answers on input words. -/
namespace FiniteTests

universe u v
variable {Y : Type u} {Z : Type v}

-- Finitely many existential witnesses have a common strict upper bound.
theorem bound {p : Nat → Nat → Prop} {b : Nat} (h : ∀ j < b, ∃ i, p j i) :
    ∃ n, ∀ j < b, ∃ i < n, p j i := by
  induction b with
  | zero => exact ⟨0, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ b ih =>
    obtain ⟨n, hn⟩ := ih fun j hj => h j (by omega)
    obtain ⟨i, hi⟩ := h b (by omega)
    refine ⟨max n (i + 1), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with small | rfl
    · obtain ⟨r, hr, pr⟩ := hn j small
      exact ⟨r, by omega, pr⟩
    · exact ⟨i, by omega, hi⟩

-- The candidates can vary with the challenge size n, within a fixed pool b.
theorem finite_pool {p : Nat → Nat → Prop} {b : Nat}
    (h : ∀ n, ∃ j < b, ∀ i < n, p j i) : ∃ j < b, ∀ i, p j i := by
  apply Classical.byContradiction
  intro none
  have defeats : ∀ j < b, ∃ i, ¬ p j i :=
    fun j hj => Classical.not_forall.mp fun all => none ⟨j, hj, all⟩
  obtain ⟨n, hn⟩ := bound defeats
  obtain ⟨j, hj, wins⟩ := h n
  obtain ⟨i, hi, loses⟩ := hn j hj
  exact loses (wins i hi)

def represented (A : Nat → Z) (x : Z) : Prop := ∃ i, A i = x

variable (A B : Nat → Nat → Y)

-- b bounds candidates, n bounds challenges, m bounds observations.
def Window (b n m : Nat) : Prop :=
  ∃ j < b, ∀ i < n, ∃ t < m, A i t ≠ B j t

instance [DecidableEq Y] (b n m : Nat) : Decidable (Window A B b n m) := by
  unfold Window
  infer_instance

theorem bounded_iff (b : Nat) :
    (∀ n, ∃ m, Window A B b n m) ↔ ∃ j < b, ¬ represented A (B j) := by
  constructor
  · intro h
    have pool : ∀ n, ∃ j < b, ∀ i < n, A i ≠ B j := by
      intro n
      obtain ⟨_, j, hj, wins⟩ := h n
      refine ⟨j, hj, fun i hi eq => ?_⟩
      obtain ⟨t, _, ne⟩ := wins i hi
      exact ne (congrFun eq t)
    obtain ⟨j, hj, all⟩ := finite_pool (p := fun j i => A i ≠ B j) pool
    exact ⟨j, hj, fun ⟨i, eq⟩ => all i eq⟩
  · rintro ⟨j, hj, absent⟩ n
    have differs : ∀ i < n, ∃ t, A i t ≠ B j t :=
      fun i _ => Classical.not_forall.mp fun eq => absent ⟨i, funext eq⟩
    obtain ⟨m, hm⟩ := bound differs
    exact ⟨m, j, hj, hm⟩

theorem separation_iff (incl : ∀ x, represented A x → represented B x) :
    represented A ≠ represented B ↔ ∃ b, ∀ n, ∃ m, Window A B b n m := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro none
    apply ne
    funext x
    apply propext
    refine ⟨incl x, ?_⟩
    rintro ⟨j, rfl⟩
    exact Classical.byContradiction fun miss =>
      none ⟨j + 1, (bounded_iff A B _).mpr ⟨j, Nat.lt_succ_self j, miss⟩⟩
  · rintro ⟨b, hb⟩ eq
    obtain ⟨j, _, miss⟩ := (bounded_iff A B b).mp hb
    exact miss (eq.symm ▸ show represented B (B j) from ⟨j, rfl⟩)

-- Fixing the observation bound loses the result whenever A can fit finite data.
theorem no_fixed_window
    (dense : ∀ x : Nat → Y, ∀ m, ∃ i, ∀ t < m, A i t = x t) (b m : Nat) :
    ∃ n, ¬ Window A B b n m := by
  obtain ⟨n, hn⟩ := bound (b := b) (p := fun j i => ∀ t < m, A i t = B j t)
    (fun j _ => dense (B j) m)
  refine ⟨n, ?_⟩
  rintro ⟨j, hj, wins⟩
  obtain ⟨i, hi, agrees⟩ := hn j hj
  obtain ⟨t, ht, differs⟩ := wins i hi
  exact differs (agrees t ht)

-- Allowing b to grow can even make a family appear to beat itself.
def singleton (i t : Nat) : Bool := decide (i = t)

theorem growing_pool (n : Nat) : Window singleton singleton (n + 1) n (n + 1) := by
  refine ⟨n, Nat.lt_succ_self n, fun i hi => ⟨n, Nat.lt_succ_self n, ?_⟩⟩
  simp [singleton, Nat.ne_of_lt hi]

end FiniteTests
