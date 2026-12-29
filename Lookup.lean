import Machines

/- A deterministic machine can match an arbitrary language on all words up to
   any chosen length. The table may grow with the cutoff. The clock is linear. -/
namespace Clocked.Lookup

def block (code : List Row) (q : Nat) (rows : List Row) : Prop :=
  ∀ i, i < rows.length → code[q + i]? = rows[i]?

variable {code xs ys : List Row} {q : Nat} {r : Row}

theorem block.head (h : block code q (r :: xs)) : code[q]? = some r := by
  simpa using h 0 (by simp)

theorem block.tail (h : block code q (r :: xs)) : block code (q + 1) xs := by
  intro i hi
  rw [show q + 1 + i = q + (i + 1) by omega]
  exact h (i + 1) (by simpa using hi)

theorem block.left (h : block code q (xs ++ ys)) : block code q xs := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]

theorem block.right (h : block code q (xs ++ ys)) : block code (q + xs.length) ys := by
  intro i hi
  rw [Nat.add_assoc, h (xs.length + i) (by simpa using hi),
      List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

def answer (b : Bool) : List Action := if b then [.accept] else []

-- A row branches on the next input bit. Each subtree is stored contiguously.
def tree : Nat → Nat → Language → List Row
  | 0, _, f => [⟨answer (f []), [], []⟩]
  | d + 1, q, f =>
    let left := tree d (q + 1) (fun w => f (false :: w))
    let right := tree d (q + 1 + left.length) (fun w => f (true :: w))
    ⟨answer (f []), [.step none .right (q + 1)],
      [.step none .right (q + 1 + left.length)]⟩ :: (left ++ right)

theorem tree_correct (d : Nat) (f : Language) (h : block code q (tree d q f))
    (w : Word) (l : List Symbol) :
    run code (w.length + 1) q ⟨l, w.map some⟩ =
      if w.length ≤ d then f w else false := by
  induction d generalizing q f w l with
  | zero =>
    rw [tree] at h
    cases w with
    | nil => rw [run, h.head]; cases e : f [] <;> simp [Tape.read, Row.actions, answer, e]
    | cons b w => rw [run, h.head]; cases b <;> simp [Tape.read, Row.actions]
  | succ d ih =>
    rw [tree] at h
    cases w with
    | nil => rw [run, h.head]; cases e : f [] <;> simp [Tape.read, Row.actions, answer, e]
    | cons b w =>
      rw [run, h.head]
      cases b
      · simpa [Tape.read, Row.actions, Tape.writeMove] using
          ih (fun v => f (false :: v)) h.tail.left w (none :: l)
      · simpa [Tape.read, Row.actions, Tape.writeMove] using
          ih (fun v => f (true :: v)) h.tail.right w (none :: l)

theorem tree_deterministic (d q : Nat) (f : Language) :
    ∀ r ∈ tree d q f, r.blank.length ≤ 1 ∧ r.zero.length ≤ 1 ∧ r.one.length ≤ 1 := by
  have short (b : Bool) : (answer b).length ≤ 1 := by cases b <;> decide
  induction d generalizing q f with
  | zero => simp [tree, short]
  | succ d ih =>
    intro r hr
    rw [tree] at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨short _, Nat.le_refl 1, Nat.le_refl 1⟩
    · rcases List.mem_append.mp hr with hl | hr
      · exact ih _ _ r hl
      · exact ih _ _ r hr

def cutoff (d : Nat) (f : Language) : Deterministic :=
  ⟨⟨tree d 0 f, 0, 1⟩, tree_deterministic d 0 f⟩

theorem eval_cutoff (d : Nat) (f : Language) (w : Word) :
    evalD (cutoff d f) w = if w.length ≤ d then f w else false := by
  have full : block (tree d 0 f) 0 (tree d 0 f) := fun i _ => by rw [Nat.zero_add]
  simpa [evalD, eval, cutoff, Machine.clock, Tape.start] using tree_correct d f full w []

-- Every language is a pointwise limit of linear-clock deterministic machines.
theorem pointwise (f : Language) (w : Word) :
    ∃ n, ∀ d ≥ n, evalD (cutoff d f) w = f w :=
  ⟨w.length, fun d hd => by rw [eval_cutoff, if_pos hd]⟩

def maxLength (ws : List Word) := ws.foldr (fun w n => max w.length n) 0

theorem length_le {ws : List Word} {w : Word} (hw : w ∈ ws) : w.length ≤ maxLength ws := by
  induction ws with
  | nil => simp at hw
  | cons v ws ih =>
    change w.length ≤ max v.length (maxLength ws)
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

-- A failure of Q is finitely refutable if answers on finitely many words
-- already force every language agreeing with them to fail Q as well.
def FinitelyRefutable (Q : Language → Prop) : Prop :=
  ∀ f, ¬ Q f → ∃ ws : List Word, ∀ g : Language,
    (∀ w ∈ ws, g w = f w) → ¬ Q g

-- Any such property shared by P holds for every language, even outside NP.
theorem transfer {Q : Language → Prop} (localFailure : FinitelyRefutable Q)
    (onP : ∀ f, P f → Q f) (f : Language) : Q f := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨ws, refute⟩ := localFailure f bad
  let d := cutoff (maxLength ws) f
  exact refute (evalD d) (fun w hw => (eval_cutoff _ _ w).trans (if_pos (length_le hw)))
    (onP _ ⟨d, rfl⟩)

-- If the inputs are chosen before the tests, the opponent can fit all of them.
theorem no_fixed_inputs (pool : List Machine) (inputs : List Word) :
    ∃ tests : List Deterministic, ¬ Passes pool tests inputs := by
  let copy (m : Machine) := cutoff (maxLength inputs) (eval m)
  refine ⟨pool.map copy, ?_⟩
  rintro ⟨m, hm, wins⟩
  obtain ⟨w, hw, ne⟩ := wins (copy m) (List.mem_map.mpr ⟨m, hm, rfl⟩)
  exact ne ((eval_cutoff _ _ w).trans (if_pos (length_le hw)))

-- If the pool is chosen after seeing the tests, even one deterministic
-- machine can beat the entire list. Give each opponent its own word.
theorem moving_pool (tests : List Deterministic) :
    ∃ d : Deterministic, ∃ inputs, Passes [d.val] tests inputs := by
  let flip : Language := fun w =>
    match tests[w.length]? with
    | none => false
    | some t => !(evalD t w)
  let d := cutoff tests.length flip
  have win : ∀ t ∈ tests, ∃ w, evalD t w ≠ evalD d w := by
    intro t ht
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hi
    refine ⟨List.replicate i true, ?_⟩
    simp [d, eval_cutoff, flip, Nat.le_of_lt hlt, hi]
  obtain ⟨inputs, covers⟩ := FinitePool.collect win
  exact ⟨d, inputs, d.val, List.mem_singleton_self _, covers⟩

end Clocked.Lookup
