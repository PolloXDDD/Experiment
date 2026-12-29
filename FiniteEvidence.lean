import Reductions

/- What can a bounded inspection of the reduction relation establish?
   At each inspected grade we allow all pairs of objects, even infinitely many. -/
namespace Separation

section
variable {X : Type} {S : Reductions X Nat} {a b : X}

def AgreeThrough (n : Nat) (S T : Reductions X Nat) : Prop :=
  ∀ k, k ≤ n → ∀ x y, S.reduces k x y ↔ T.reduces k x y

-- Equality always has a finite certificate. It takes two reductions.
theorem equality_has_cutoff (eq : S.cone a = S.cone b) :
    ∃ n, ∀ T, AgreeThrough n S T → T.cone a = T.cone b := by
  obtain ⟨⟨j, ab⟩, ⟨k, ba⟩⟩ := (S.cones_eq_iff a b).mp eq
  refine ⟨max j k, fun T h => (T.cones_eq_iff a b).mpr ?_⟩
  exact ⟨⟨j, (h j (Nat.le_max_left _ _) a b).mp ab⟩,
         ⟨k, (h k (Nat.le_max_right _ _) b a).mp ba⟩⟩
end

namespace Example

abbrev Point := Nat × Nat
def a : Point := (0, 0)
def b : Point := (1, 1)

-- The first coordinate can grow by k. The second can grow only when
-- the grade exceeds n and the proposition p holds.
def system (p : Prop) (n : Nat) : Reductions Point Nat where
  reduces k x y := x.1 ≤ y.1 + k ∧ (x.2 ≤ y.2 ∨ (n < k ∧ p))
  unit := 0
  cost k j := k + j + k * j
  identity := by
    intro x
    exact ⟨Nat.le_refl _, Or.inl (Nat.le_refl _)⟩
  compose := by
    rintro j k x y z ⟨h, hx⟩ ⟨g, hy⟩
    refine ⟨by omega, ?_⟩
    rcases hx with hx | ⟨hj, hp⟩
    · rcases hy with hy | ⟨hk, hp⟩
      · exact Or.inl (Nat.le_trans hx hy)
      · exact Or.inr ⟨by omega, hp⟩
    · exact Or.inr ⟨by omega, hp⟩
  right_unit := by
    intro k
    simp

theorem monotone (p : Prop) (n : Nat) {j k : Nat} (jk : j ≤ k) (x y : Point) :
    (system p n).reduces j x y → (system p n).reduces k x y := by
  simp only [system]
  rintro ⟨h, e | ⟨hj, hp⟩⟩
  · exact ⟨by omega, Or.inl e⟩
  · exact ⟨by omega, Or.inr ⟨by omega, hp⟩⟩

theorem forward (p : Prop) (n : Nat) : (system p n).reduces 0 a b := by
  simp [system, a, b]

-- At every grade the level for a is a proper subset of the level for b.
theorem strict_levels (p : Prop) (n k : Nat) :
    (∀ x, (system p n).reduces k x a → (system p n).reduces k x b) ∧
    ∃ x, (system p n).reduces k x b ∧ ¬ (system p n).reduces k x a := by
  constructor
  · intro x h
    simpa [system] using (system p n).compose h (forward p n)
  · refine ⟨(k + 1, 0), ?_, ?_⟩ <;> simp [system, a, b] <;> omega

-- The outcome for the unions can encode any proposition p.
theorem equality_iff (p : Prop) (n : Nat) :
    (system p n).cone a = (system p n).cone b ↔ p := by
  rw [(system p n).cones_eq_iff]
  constructor
  · rintro ⟨_, k, hk⟩
    simp [Reductions.level, system, a, b] at hk
    exact hk.2.2
  · intro hp
    exact ⟨⟨0, forward p n⟩, ⟨n + 1, by simp [Reductions.level, system, a, b, hp]⟩⟩

theorem agree (p q : Prop) (n : Nat) : AgreeThrough n (system p n) (system q n) := by
  intro k hk x y
  simp [system, Nat.not_lt.mpr hk]

-- One fixed separated system has matching equal-cone systems at every cutoff.
theorem no_cutoff :
    ∃ S : Reductions Point Nat, S.cone a ≠ S.cone b ∧
      ∀ n, ∃ T, AgreeThrough n S T ∧ T.cone a = T.cone b := by
  refine ⟨system False 0, (equality_iff False 0).mp, fun n => ?_⟩
  refine ⟨system True n, ?_, (equality_iff True n).mpr trivial⟩
  intro k hk x y
  simp [system, Nat.not_lt.mpr hk]

end Example
end Separation
