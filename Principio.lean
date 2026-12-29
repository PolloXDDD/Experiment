/- Separación por límites uniformes. Lean 4.19, sin dependencias externas.
   X es el tipo de objetos. I y J indexan niveles. Cada k : K permite
   traducir un nivel j : J a un límite f k j : I. -/
namespace Separacion

universe u v w z
variable {X : Type u} {I : Type v} {J : Type w} {K : Type z}
variable {A : I → X → Prop} {B : J → X → Prop} {f : K → J → I}

def total (C : I → X → Prop) (x : X) : Prop := ∃ i, C i x

-- Si cada objeto de B cae en algún nivel de A, una sola traducción sirve a todos.
def Uniformiza (A : I → X → Prop) (B : J → X → Prop) (f : K → J → I) : Prop :=
  (∀ x, total B x → total A x) → ∃ k, ∀ j x, B j x → A (f k j) x

-- El objeto x y el nivel j pueden cambiar con k.
def Desborde (A : I → X → Prop) (B : J → X → Prop) (f : K → J → I) : Prop :=
  ∀ k, ∃ j x, B j x ∧ ¬ A (f k j) x

-- Un mismo objeto escapa a todos los niveles. La prueba no lo identifica.
theorem salto (u : Uniformiza A B f) (d : Desborde A B f) :
    ∃ x, total B x ∧ ¬ total A x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨k, hk⟩ := u fun x bx => Classical.byContradiction fun na => no ⟨x, bx, na⟩
  obtain ⟨j, x, bx, falla⟩ := d k
  exact falla (hk j x bx)

-- Un objeto de referencia basta si sus límites se transfieren con coste controlado.
theorem por_referencia
    (ref : ∃ r, total B r ∧
      ∀ i, A i r → ∃ k, ∀ j x, B j x → A (f k j) x) :
    Uniformiza A B f := by
  obtain ⟨r, br, tr⟩ := ref
  intro cubre
  obtain ⟨i, ir⟩ := cubre r br
  exact tr i ir

-- Con la inclusión habitual, el desborde recoge exactamente la dificultad restante.
theorem criterio (incl : ∀ x, total A x → total B x) (u : Uniformiza A B f) :
    total A ≠ total B ↔ Desborde A B f := by
  constructor
  · intro ne k
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    apply propext
    refine ⟨incl x, ?_⟩
    rintro ⟨j, bx⟩
    exact ⟨f k j, Classical.byContradiction fun na => no ⟨j, x, bx, na⟩⟩
  · intro d eq
    obtain ⟨x, bx, na⟩ := salto u d
    exact na (eq.symm ▸ bx)

end Separacion
