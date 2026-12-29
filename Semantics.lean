import Machines

/- An inductive account of an accepting branch, independent of the Boolean
   search through the transition table. -/
namespace Clocked

def Offered (code : List Row) (q : Nat) (t : Tape) (a : Action) : Prop :=
  ∃ r, code[q]? = some r ∧ a ∈ r.actions t.read

inductive Accepts (code : List Row) : Nat → Nat → Tape → Prop where
  | now {fuel q t} :
      Offered code q t .accept → Accepts code (fuel + 1) q t
  | later {fuel q t s d j} :
      Offered code q t (.step s d j) →
      Accepts code fuel j (t.writeMove s d) → Accepts code (fuel + 1) q t

variable {code : List Row} {fuel q : Nat} {t : Tape}

theorem sound (h : run code fuel q t = true) : Accepts code fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [run] at h
  | succ n ih =>
    rw [run] at h
    cases hr : code[q]? with
    | none => simp [hr] at h
    | some row =>
      rw [hr] at h
      obtain ⟨a, ha, ok⟩ := List.any_eq_true.mp h
      cases a with
      | accept => exact .now ⟨row, hr, ha⟩
      | reject => contradiction
      | step s d j => exact .later ⟨row, hr, ha⟩ (ih ok)

theorem complete (h : Accepts code fuel q t) : run code fuel q t = true := by
  induction h with
  | now offer =>
    obtain ⟨row, hr, ha⟩ := offer
    rw [run, hr]
    exact List.any_eq_true.mpr ⟨.accept, ha, rfl⟩
  | later offer _ ih =>
    obtain ⟨row, hr, ha⟩ := offer
    rw [run, hr]
    exact List.any_eq_true.mpr ⟨.step _ _ _, ha, ih⟩

theorem run_iff : run code fuel q t = true ↔ Accepts code fuel q t := ⟨sound, complete⟩

theorem unique_action (m : Deterministic) {a b : Action}
    (ha : Offered m.val.code q t a) (hb : Offered m.val.code q t b) : a = b := by
  obtain ⟨r, hr, ma⟩ := ha
  obtain ⟨s, hs, mb⟩ := hb
  have same : r = s := Option.some.inj (hr.symm.trans hs)
  subst s
  obtain ⟨blank, zero, one⟩ := m.property r (List.mem_of_getElem? hr)
  have len : (r.actions t.read).length ≤ 1 := by
    cases t.read with
    | none => exact blank
    | some bit => cases bit <;> assumption
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ma
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp mb
  have ij : i = j := Fin.ext (by omega)
  rw [ij]

theorem np_iff_branches (L : Language) :
    NP L ↔ ∃ m : Machine, ∀ w, L w = true ↔ Accepts m.code (m.clock w) 0 (Tape.start w) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, fun _ => run_iff⟩
  · rintro ⟨m, h⟩
    exact ⟨m, funext fun w => Bool.eq_iff_iff.mpr (run_iff.trans (h w).symm)⟩

end Clocked
