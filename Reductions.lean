import Principle

/- A graded reduction from x to y has a cost label. No particular objects,
   model of computation, order on costs, or arithmetic are required. -/
namespace Separation

universe u v

structure Reductions (X : Type u) (G : Type v) where
  reduces : G → X → X → Prop
  unit : G
  cost : G → G → G
  identity : ∀ x, reduces unit x x
  compose : ∀ {j k x y z}, reduces j x y → reduces k y z → reduces (cost k j) x z
  right_unit : ∀ k, cost k unit = k

namespace Reductions
variable {X : Type u} {G : Type v} (S : Reductions X G) {a b : X}

def level (target : X) (grade : G) (x : X) : Prop := S.reduces grade x target
abbrev cone (target : X) : X → Prop := total (S.level target)

theorem inclusion (ab : S.cone b a) : ∀ x, S.cone a x → S.cone b x := by
  obtain ⟨k, hk⟩ := ab
  rintro x ⟨j, hj⟩
  exact ⟨S.cost k j, S.compose hj hk⟩

theorem cones_eq_iff (a b : X) :
    S.cone a = S.cone b ↔ S.cone b a ∧ S.cone a b := by
  constructor
  · intro eq
    exact ⟨eq ▸ show S.cone a a from ⟨S.unit, S.identity a⟩,
           eq.symm ▸ show S.cone b b from ⟨S.unit, S.identity b⟩⟩
  · rintro ⟨ab, ba⟩
    exact funext fun x => propext ⟨S.inclusion ab x, S.inclusion ba x⟩

-- The reference object is b. Composition transfers any bound on b uniformly.
theorem uniformity (a b : X) : Uniformity (S.level a) (S.level b) S.cost := by
  apply uniformity_of_reference
  exact ⟨b, ⟨S.unit, S.identity b⟩, fun i hi => ⟨i, fun _ _ h => S.compose h hi⟩⟩

theorem separation (ab : S.cone b a) :
    S.cone a ≠ S.cone b ↔ Gaps (S.level a) (S.level b) S.cost :=
  separation_iff_gaps (S.inclusion ab) (S.uniformity a b)

-- Every witness on the right reduces to b at the same fixed grade.
-- The witness may still vary with k.
theorem fixed_level (ab : S.cone b a) :
    S.cone a ≠ S.cone b ↔
      ∀ k, ∃ x, S.reduces S.unit x b ∧ ¬ S.reduces k x a := by
  constructor
  · intro ne k
    exact ⟨b, S.identity b, fun ba => ne ((S.cones_eq_iff a b).mpr ⟨ab, ⟨k, ba⟩⟩)⟩
  · intro gap
    apply (S.separation ab).mpr
    intro k
    obtain ⟨x, xb, nx⟩ := gap k
    refine ⟨S.unit, x, xb, ?_⟩
    rw [S.right_unit]
    exact nx

end Reductions
end Separation
