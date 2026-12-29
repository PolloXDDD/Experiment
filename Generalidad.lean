/- Lean 4, sin Mathlib. Los tamaños y el tipo de las entradas son arbitrarios. -/

abbrev Matriz (m n : Nat) (R : Type) := Fin m → Fin n → R
variable {m n : Nat} {R : Type}

def transpuesta (M : Matriz m n R) : Matriz n m R := fun j i => M i j

-- Una sola prueba vale para todas las matrices, incluidas las rectangulares.
theorem doble_transpuesta (M : Matriz m n R) :
    transpuesta (transpuesta M) = M := rfl

-- Para probar que alguna matriz cumple Q, basta refutar que todas fallen.
theorem alguna_matriz (Q : Matriz m n R → Prop)
    (h : ¬ ∀ M, ¬ Q M) : ∃ M, Q M :=
  Classical.not_forall_not.mp h

-- La ida garantiza una entrada distinta sin tener que localizarla.
theorem entrada_distinta (A B : Matriz m n R) :
    A ≠ B ↔ ∃ i j, A i j ≠ B i j := by
  simp only [ne_eq, funext_iff, Classical.not_forall]

-- C y D son clases abstractas. C x significa que x pertenece a C.
-- Bajo la inclusión C ⊆ D, las dos formulaciones son equivalentes.
theorem separacion {α : Type} (C D : α → Prop) (sub : ∀ x, C x → D x) :
    C ≠ D ↔ ∃ x, D x ∧ ¬ C x := by
  have igualdad : C = D ↔ ∀ x, D x → C x :=
    ⟨fun h => h ▸ fun _ dx => dx, fun f => funext fun x => propext ⟨sub x, f x⟩⟩
  rw [ne_eq, igualdad, Classical.not_forall]
  exact exists_congr fun _ => Classical.not_imp

-- La inclusión por sí sola admite C = D.
theorem inclusion_no_basta {α : Type} :
    ¬ (∀ C D : α → Prop, (∀ x, C x → D x) → C ≠ D) :=
  fun h => h (fun _ => True) (fun _ => True) (fun _ hx => hx) rfl
