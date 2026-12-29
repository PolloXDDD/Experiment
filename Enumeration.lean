import Challenges

/- The same languages in two different orders can pass every challenge
   in a proposed countable list of schedules. The choice of enumeration
   depends on the list. No assertion about the fixed machine codes follows. -/
namespace Challenges
open FiniteTests

theorem largest_mono (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    largest f i ≤ largest f j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

-- Put the singleton {t} after all scheduled opponents relevant at budget t+2.
def delay (F : Nat → Nat → Nat) (t : Nat) : Nat :=
  t + 1 + largest (fun s => largest (fun i => F i (s + 2)) (s + 2)) t

theorem ordered (F : Nat → Nat → Nat) {s t : Nat} (lt : s < t) :
    delay F s < delay F t := by
  have h := largest_mono (fun r => largest (fun i => F i (r + 2)) (r + 2)) (Nat.le_of_lt lt)
  unfold delay
  omega

theorem delay_eq (F : Nat → Nat → Nat) (s t : Nat) : delay F s = delay F t ↔ s = t := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy s t with lt | eq | gt
    · exact False.elim (Nat.ne_of_lt (ordered F lt) h)
    · exact eq
    · exact False.elim (Nat.ne_of_lt (ordered F gt) h.symm)
  · intro eq
    rw [eq]

theorem delayed_past (F : Nat → Nat → Nat) {i t : Nat} (h : i ≤ t + 2) :
    F i (t + 2) < delay F t := by
  have inner := le_largest (fun r => F r (t + 2)) h
  have outer := le_largest (fun s => largest (fun j => F j (s + 2)) (s + 2))
    (Nat.le_refl t)
  dsimp only at inner outer
  unfold delay
  omega

-- Both enumerate the empty language and all singletons. Extra slots are empty.
def fast (j t : Nat) : Bool := decide (j = t + 1)
def slow (F : Nat → Nat → Nat) (j t : Nat) : Bool := decide (j = delay F t)

theorem singleton_at (F : Nat → Nat → Nat) (t : Nat) :
    slow F (delay F t) = fast (t + 1) := by
  funext s
  simp [slow, fast, delay_eq]

theorem same_languages (F : Nat → Nat → Nat) :
    represented (slow F) = represented fast := by
  funext L
  apply propext
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hit : ∃ t, j = delay F t
    · obtain ⟨t, rfl⟩ := hit
      exact ⟨t + 1, (singleton_at F t).symm⟩
    · refine ⟨0, ?_⟩
      funext t
      have miss : j ≠ delay F t := fun eq => hit ⟨t, eq⟩
      simp [fast, slow, miss]
  · rintro ⟨j, rfl⟩
    cases j with
    | zero =>
      refine ⟨0, ?_⟩
      funext t
      have pos : 0 ≠ delay F t := by unfold delay; omega
      simp [fast, slow, pos]
    | succ t => exact ⟨delay F t, singleton_at F t⟩

theorem scheduled_success (F : Nat → Nat → Nat) (i t : Nat) (h : i ≤ t + 2) :
    Window (slow F) fast (t + 2) (F i (t + 2)) (t + 1) := by
  refine ⟨t + 1, Nat.lt_succ_self _, fun j hj => ⟨t, Nat.lt_succ_self _, ?_⟩⟩
  have diff := Nat.ne_of_lt (Nat.lt_trans hj (delayed_past F h))
  simp [fast, slow, diff]

theorem no_uniform_bound (F : Nat → Nat → Nat) :
    ¬ ∃ b, ∀ n, ∃ m, Window (slow F) fast b n m := by
  have sub : ∀ x, represented (slow F) x → represented fast x := by
    rw [same_languages F]
    exact fun _ h => h
  exact fun bound => (separation_iff _ _ sub).mpr bound (same_languages F)

end Challenges
