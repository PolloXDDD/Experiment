import Threshold

/- Exact finite capacity when the input list has to be announced first. -/
namespace Clocked.Threshold

def patch (w : Word) (v : Bool) (f : Language) : Language :=
  fun u => if u = w then v else f u

-- Enumerate all settings of the answers on this list. Repetitions are harmless.
def fillings : List Word → List Language
  | [] => [fun _ => false]
  | w :: ws =>
    let rest := fillings ws
    rest.map (patch w false) ++ rest.map (patch w true)

theorem fillings_length (ws : List Word) : (fillings ws).length = 2 ^ ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [fillings, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem fillings_cover (ws : List Word) (L : Language) :
    ∃ f ∈ fillings ws, ∀ w ∈ ws, f w = L w := by
  induction ws with
  | nil => exact ⟨fun _ => false, List.mem_singleton_self _, by simp⟩
  | cons w ws ih =>
    obtain ⟨f, hf, correct⟩ := ih
    refine ⟨patch w (L w) f, ?_, ?_⟩
    · rw [fillings]
      apply List.mem_append.mpr
      cases L w
      · exact Or.inl (List.mem_map.mpr ⟨f, hf, rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨f, hf, rfl⟩)
    · intro u hu
      by_cases eq : u = w
      · simp [patch, eq]
      · exact (if_neg eq).trans (correct u ((List.mem_cons.mp hu).resolve_left eq))

-- A list of 2^r deterministic machines covers all answer patterns on r words.
theorem exhaustive (ws : List Word) :
    ∃ tests : List Deterministic, tests.length = 2 ^ ws.length ∧
      ∀ L : Language, ∃ d ∈ tests, ∀ w ∈ ws, evalD d w = L w := by
  let copy := Lookup.cutoff (Lookup.maxLength ws)
  refine ⟨(fillings ws).map copy, by simp [fillings_length], ?_⟩
  intro L
  obtain ⟨f, hf, correct⟩ := fillings_cover ws L
  refine ⟨copy f, List.mem_map.mpr ⟨f, hf, rfl⟩, fun w hw => ?_⟩
  exact (Lookup.eval_cutoff _ _ w).trans ((if_pos (Lookup.length_le hw)).trans (correct w hw))

def Fixed (b n r : Nat) : Prop :=
  ∃ pool : List Machine, pool.length ≤ b ∧ ∃ ws : List Word, ws.length ≤ r ∧
    ∀ tests : List Deterministic, tests.length ≤ n → Passes pool tests ws

-- b candidates, n opponents, r words. The same pool and words must work
-- against every list of n opponents, without a bound on their program size.
theorem fixed_iff (b n r : Nat) : Fixed b n r ↔ n < b ∧ n < 2 ^ r := by
  constructor
  · rintro ⟨pool, size, ws, len, win⟩
    constructor
    · apply Nat.lt_of_not_ge
      intro enough
      let copy := fun m => Lookup.cutoff (Lookup.maxLength ws) (eval m)
      obtain ⟨m, hm, beats⟩ := win (pool.map copy) (by rw [List.length_map]; omega)
      obtain ⟨w, hw, ne⟩ := beats (copy m) (List.mem_map.mpr ⟨m, hm, rfl⟩)
      exact ne ((Lookup.eval_cutoff _ _ w).trans (if_pos (Lookup.length_le hw)))
    · apply Nat.lt_of_not_ge
      intro enough
      obtain ⟨tests, count, covers⟩ := exhaustive ws
      have le : tests.length ≤ n := count ▸ Nat.le_trans (Nat.pow_le_pow_right (by decide) len) enough
      obtain ⟨m, _, beats⟩ := win tests le
      obtain ⟨d, hd, same⟩ := covers (eval m)
      obtain ⟨w, hw, ne⟩ := beats d hd
      exact ne (same w hw)
  · rintro ⟨big, cap⟩
    obtain ⟨pool, size, _, win⟩ := one_extra n r cap
    exact ⟨pool, by omega, Patterns.probes r, by simp [Patterns.probes], win⟩

end Clocked.Threshold
