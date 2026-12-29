/- Elementary examples of universal and existential quantification. -/
namespace Generality

abbrev Matrix (m n : Nat) (R : Type) := Fin m → Fin n → R
variable {m n : Nat} {R : Type}

def transpose (M : Matrix m n R) : Matrix n m R := fun j i => M i j

-- The same proof works for every matrix, including rectangular ones.
theorem transpose_twice (M : Matrix m n R) :
    transpose (transpose M) = M := rfl

-- Refuting universal failure proves existence without naming a matrix.
theorem some_matrix (Q : Matrix m n R → Prop)
    (h : ¬ ∀ M, ¬ Q M) : ∃ M, Q M :=
  Classical.not_forall_not.mp h

-- The forward direction gives a differing entry without locating it.
theorem differing_entry (A B : Matrix m n R) :
    A ≠ B ↔ ∃ i j, A i j ≠ B i j := by
  simp only [ne_eq, funext_iff, Classical.not_forall]

-- C and D are arbitrary classes. C x means x belongs to C.
theorem separation {α : Type} (C D : α → Prop) (sub : ∀ x, C x → D x) :
    C ≠ D ↔ ∃ x, D x ∧ ¬ C x := by
  have equal : C = D ↔ ∀ x, D x → C x :=
    ⟨fun h => h ▸ fun _ dx => dx, fun f => funext fun x => propext ⟨sub x, f x⟩⟩
  rw [ne_eq, equal, Classical.not_forall]
  exact exists_congr fun _ => Classical.not_imp

-- Inclusion alone allows the two classes to coincide.
theorem inclusion_is_insufficient {α : Type} :
    ¬ (∀ C D : α → Prop, (∀ x, C x → D x) → C ≠ D) :=
  fun h => h (fun _ => True) (fun _ => True) (fun _ hx => hx) rfl

end Generality
