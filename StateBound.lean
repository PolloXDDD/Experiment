import Encoding
import Lookup

/- Quantitative limit of the finite-stage argument. A deterministic machine
   with fewer than 2n states can beat any prescribed list of n languages. -/
namespace Clocked

theorem Lookup.tree_size (d q : Nat) (f : Language) :
    (Lookup.tree d q f).length + 1 = 2 ^ (d + 1) := by
  induction d generalizing q f with
  | zero => rfl
  | succ d ih =>
    have hl := ih (q + 1) (fun w => f (false :: w))
    have hr := ih (q + 1 + (Lookup.tree d (q + 1) (fun w => f (false :: w))).length)
      (fun w => f (true :: w))
    rw [Lookup.tree, Nat.pow_succ]
    simp only [List.length_cons, List.length_append]
    omega

theorem word_short {i n : Nat} (hi : i < n) : (word i).length ≤ n.log2 := by
  have h := (index_bounds (word i)).1
  rw [index_word] at h
  exact Nat.le_of_not_lt (fun lt => by
    have impossible := (Nat.log2_lt (n := n) (by omega)).mp lt
    omega)

-- Even noncomputable target languages are allowed. Only one answer per
-- language is built into the finite table. The code may depend on the list.
theorem small_counterexample (targets : List Language) (pos : 0 < targets.length) :
    ∃ d : Deterministic, d.val.code.length < 2 * targets.length ∧
      (∀ w, d.val.clock w = w.length + 1) ∧
      ∀ L ∈ targets, ∃ w, w.length ≤ targets.length.log2 ∧ evalD d w ≠ L w := by
  let opposite : Language := fun w =>
    match targets[index w]? with
    | some L => !(L w)
    | none => false
  let depth := targets.length.log2
  refine ⟨Lookup.cutoff depth opposite, ?_, ?_, ?_⟩
  · change (Lookup.tree depth 0 opposite).length < 2 * targets.length
    have size := Lookup.tree_size depth 0 opposite
    rw [Nat.pow_succ] at size
    have bound : 2 ^ depth ≤ targets.length := Nat.log2_self_le (Nat.ne_of_gt pos)
    omega
  · intro w
    simp [Lookup.cutoff, Machine.clock]
  · intro L inList
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp inList
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨word i, word_short hlt, ?_⟩
    rw [Lookup.eval_cutoff, if_pos (word_short hlt)]
    simp [opposite, hi]

end Clocked
