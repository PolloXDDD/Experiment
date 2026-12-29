/- X is an arbitrary type of objects. I and J index two families of levels.
   Each k : K gives a rule sending level j : J to a bound f k j : I. -/
namespace Separation

universe u v w z
variable {X : Type u} {I : Type v} {J : Type w} {K : Type z}
variable {A : I → X → Prop} {B : J → X → Prop} {f : K → J → I}

def total (C : I → X → Prop) (x : X) : Prop := ∃ i, C i x

-- If every B object belongs to some A level, one rule covers them all.
def Uniformity (A : I → X → Prop) (B : J → X → Prop) (f : K → J → I) : Prop :=
  (∀ x, total B x → total A x) → ∃ k, ∀ j x, B j x → A (f k j) x

-- Each rule fails somewhere. Both the level and the object may depend on k.
def Gaps (A : I → X → Prop) (B : J → X → Prop) (f : K → J → I) : Prop :=
  ∀ k, ∃ j x, B j x ∧ ¬ A (f k j) x

-- Classical logic gives one object outside every A level without naming it.
theorem separate (u : Uniformity A B f) (g : Gaps A B f) :
    ∃ x, total B x ∧ ¬ total A x := by
  apply Classical.byContradiction
  intro none
  obtain ⟨k, hk⟩ := u fun x bx => Classical.byContradiction fun na => none ⟨x, bx, na⟩
  obtain ⟨j, x, bx, fails⟩ := g k
  exact fails (hk j x bx)

-- It suffices to transfer bounds on a reference object to an entire family.
theorem uniformity_of_reference
    (ref : ∃ r, total B r ∧
      ∀ i, A i r → ∃ k, ∀ j x, B j x → A (f k j) x) :
    Uniformity A B f := by
  obtain ⟨r, br, transfer⟩ := ref
  intro cover
  obtain ⟨i, ir⟩ := cover r br
  exact transfer i ir

-- Under inclusion and uniformity, the gaps carry the remaining proof obligation.
theorem separation_iff_gaps (incl : ∀ x, total A x → total B x) (u : Uniformity A B f) :
    total A ≠ total B ↔ Gaps A B f := by
  constructor
  · intro ne k
    apply Classical.byContradiction
    intro none
    apply ne
    funext x
    apply propext
    refine ⟨incl x, ?_⟩
    rintro ⟨j, bx⟩
    exact ⟨f k j, Classical.byContradiction fun na => none ⟨j, x, bx, na⟩⟩
  · intro g eq
    obtain ⟨x, bx, na⟩ := separate u g
    exact na (eq.symm ▸ bx)

end Separation
