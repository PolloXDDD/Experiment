import StateBound

/- An n+1 member pool wins against n opponents. It suffices to measure the
   answers on r fixed words, with n < 2^r. Each candidate is deterministic. -/
namespace Clocked.Patterns

theorem missing (xs : List Nat) (n : Nat) (h : xs.length ≤ n) : ∃ i ≤ n, i ∉ xs := by
  induction n generalizing xs with
  | zero =>
    have eq : xs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨0, Nat.le_refl _, by simp [eq]⟩
  | succ n ih =>
    by_cases hit : n + 1 ∈ xs
    · have short : (xs.erase (n + 1)).length ≤ n := by
        rw [List.length_erase_of_mem hit]
        omega
      obtain ⟨i, hi, absent⟩ := ih _ short
      exact ⟨i, by omega, fun hx => absent ((List.mem_erase_of_ne (by omega)).mpr hx)⟩
    · exact ⟨n + 1, Nat.le_refl _, hit⟩

def pattern (r i : Nat) := word (2 ^ r - 1 + i)
def signature (r : Nat) (L : Language) :=
  index ((List.range r).map fun t => L (word t)) - (2 ^ r - 1)

theorem pattern_length {r i : Nat} (h : i < 2 ^ r) : (pattern r i).length = r := by
  have bounds := index_bounds (pattern r i)
  rw [show index (pattern r i) = 2 ^ r - 1 + i from index_word _] at bounds
  rcases Nat.lt_trichotomy (pattern r i).length r with lt | eq | gt
  · have tooSmall := Nat.pow_le_pow_right (n := 2) (by decide)
      (show (pattern r i).length + 1 ≤ r from lt)
    omega
  · exact eq
  · have tooLarge := Nat.pow_le_pow_right (n := 2) (by decide)
      (show r + 1 ≤ (pattern r i).length from gt)
    rw [Nat.pow_succ] at tooLarge
    omega

def table (r i : Nat) : Deterministic :=
  Lookup.cutoff r.log2 (fun w => (pattern r i)[index w]?.getD false)

theorem table_correct {r i : Nat} (h : i < 2 ^ r) :
    signature r (evalD (table r i)) = i := by
  have eq : (List.range r).map (fun t => evalD (table r i) (word t)) = pattern r i := by
    apply List.ext_getElem (by simp [pattern_length h])
    intro t ht hu
    have lt : t < r := by simpa using ht
    rw [List.getElem_map, List.getElem_range]
    simp only [table, Lookup.eval_cutoff, if_pos (word_short lt), index_word,
      List.getElem?_eq_getElem hu, Option.getD_some]
  unfold signature
  rw [eq, pattern, index_word, Nat.add_sub_cancel_left]

theorem table_size (r i : Nat) (pos : 0 < r) : (table r i).val.code.length < 2 * r := by
  unfold table
  simp only [Lookup.cutoff]
  have size := Lookup.tree_size r.log2 0 (fun w => (pattern r i)[index w]?.getD false)
  rw [Nat.pow_succ] at size
  have bound := Nat.log2_self_le (Nat.ne_of_gt pos)
  omega

def pool (n r : Nat) := (List.range (n + 1)).map (table r)
def probes (r : Nat) := (List.range r).map word

-- The pool and the probes are fixed before seeing the opponents.
theorem wins {n r : Nat} (capacity : n < 2 ^ r)
    (targets : List Language) (size : targets.length ≤ n) :
    ∃ d ∈ pool n r, ∀ L ∈ targets, ∃ w ∈ probes r, L w ≠ evalD d w := by
  obtain ⟨i, hi, miss⟩ := missing (targets.map (signature r)) n (by simpa using size)
  refine ⟨table r i, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  intro L hL
  apply Classical.byContradiction
  intro none
  have same : signature r L = signature r (evalD (table r i)) := by
    unfold signature
    refine congrArg (fun xs => index xs - (2 ^ r - 1)) (List.map_congr_left ?_)
    intro t ht
    exact Classical.byContradiction fun ne =>
      none ⟨word t, List.mem_map.mpr ⟨t, ht, rfl⟩, ne⟩
  exact miss (List.mem_map.mpr ⟨L, hL, same.trans (table_correct (by omega))⟩)

end Clocked.Patterns
