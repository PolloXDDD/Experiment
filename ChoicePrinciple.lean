/- If every rule assigning one challenge to each candidate loses somewhere,
   one candidate handles all challenges. Neither type needs any structure. -/
universe u v

theorem against_every_rule {X : Type u} {Y : Type v} (R : X → Y → Prop) :
    (∀ f : X → Y, ∃ x, R x (f x)) ↔ ∃ x, ∀ y, R x y := by
  simpa only [not_exists, Classical.not_forall, Classical.not_not] using
    (not_congr (Classical.skolem (p := fun x y => ¬ R x y))).symm
