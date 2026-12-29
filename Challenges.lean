import ChoicePrinciple
import Diagonal

namespace Clocked.Arithmetic

-- The candidate budget may depend on the whole challenge rule.
theorem rules_iff : P ≠ NP ↔ ∀ f : Nat → Nat, ∃ b m, Test b (f b) m :=
  separation_iff.trans (against_every_rule (fun b n => ∃ m, Test b n m)).symm

theorem weaken {b n m b' n' m' : Nat} (h : Test b n m)
    (hb : b ≤ b') (hn : n' ≤ n) (hm : m ≤ m') : Test b' n' m' := by
  obtain ⟨j, hj, pass⟩ := h
  refine ⟨j, Nat.lt_of_lt_of_le hj hb, fun i hi => ?_⟩
  obtain ⟨t, ht, diff⟩ := pass i (Nat.lt_of_lt_of_le hi hn)
  exact ⟨t, Nat.lt_of_lt_of_le ht hm, diff⟩

-- It is enough to handle rules dominating every possible challenge schedule.
theorem cofinal_iff (rules : (Nat → Nat) → Prop)
    (cover : ∀ f : Nat → Nat, ∃ g, rules g ∧ ∀ b, f b ≤ g b) :
    P ≠ NP ↔ ∀ g, rules g → ∃ b m, Test b (g b) m := by
  constructor
  · exact fun ne g _ => rules_iff.mp ne g
  · intro h
    apply rules_iff.mpr
    intro f
    obtain ⟨g, hg, big⟩ := cover f
    obtain ⟨b, m, win⟩ := h g hg
    exact ⟨b, m, weaken win (Nat.le_refl _) (big b) (Nat.le_refl _)⟩

-- Bounded challenge schedules pass unconditionally.
theorem bounded_rules (g : Nat → Nat) (n : Nat) (small : ∀ b, g b ≤ n) :
    ∃ b m, Test b (g b) m :=
  ⟨_, n, weaken (explicit_stage n) (Nat.le_refl _) (small _) (Nat.le_refl _)⟩

end Clocked.Arithmetic

namespace Challenges
-- No countable family dominates all challenge functions pointwise.
theorem no_countable_cover (F : Nat → Nat → Nat) :
    ¬ ∀ f : Nat → Nat, ∃ i, ∀ b, f b ≤ F i b := by
  intro cover
  obtain ⟨i, h⟩ := cover fun b => F b b + 1
  exact Nat.not_succ_le_self _ (h i)

def largest (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => max (largest f n) (f (n + 1))

theorem le_largest (f : Nat → Nat) {i n : Nat} (h : i ≤ n) :
    f i ≤ largest f n := by
  induction n with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ n ih =>
    rw [largest]
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

-- For ANY proposed list F, these tests get easier with the budget b and
-- harder with the challenge n. Every listed rule eventually passes, yet
-- there is no uniform budget. This example concerns abstract tests only.
def exampleTest (F : Nat → Nat → Nat) (b n : Nat) : Prop :=
  n ≤ b ∨ ∃ i ≤ b, ∃ t ≤ b, n ≤ F i t

theorem countable_obstruction (F : Nat → Nat → Nat) :
    (∀ b n c k, b ≤ c → k ≤ n → exampleTest F b n → exampleTest F c k) ∧
    (∀ n, ∃ b, exampleTest F b n) ∧
    (∀ i b, i ≤ b → exampleTest F b (F i b)) ∧
    ¬ (∃ b, ∀ n, exampleTest F b n) := by
  refine ⟨?_, fun n => ⟨n, Or.inl (Nat.le_refl _)⟩, ?_, ?_⟩
  · rintro b n c k bc kn (small | ⟨i, hi, t, ht, h⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨i, by omega, t, by omega, by omega⟩
  · exact fun i b h => Or.inr ⟨i, h, b, Nat.le_refl _, Nat.le_refl _⟩
  · rintro ⟨b, all⟩
    let rowMax := fun i => largest (F i) b
    rcases all (max b (largest rowMax b) + 1) with h | ⟨i, hi, t, ht, h⟩
    · omega
    · have bound : F i t ≤ largest rowMax b :=
        Nat.le_trans (le_largest (F i) ht) (le_largest rowMax hi)
      omega

end Challenges
