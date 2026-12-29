/- The objects, challenges and observations can have arbitrary types.
   No enumeration and no decision procedure for equality of functions is needed. -/
namespace FinitePool

universe u v w z
variable {X : Type u} {Y : Type v} {W : Type w} {Z : Type z}

-- Collect one witness per member of a finite list.
theorem collect {xs : List X} {p : X → Y → Prop} (h : ∀ x ∈ xs, ∃ y, p x y) :
    ∃ ys : List Y, ∀ x ∈ xs, ∃ y ∈ ys, p x y := by
  let pick (x : {x // x ∈ xs}) := Classical.choose (h x.val x.property)
  refine ⟨xs.attach.map pick, fun x hx => ⟨pick ⟨x, hx⟩, ?_, Classical.choose_spec (h x hx)⟩⟩
  exact List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, rfl⟩

-- A finite pool that handles every finite challenge list has a universal member.
theorem compact {pool : List X} {p : X → Y → Prop}
    (h : ∀ tests : List Y, ∃ x ∈ pool, ∀ y ∈ tests, p x y) :
    ∃ x ∈ pool, ∀ y, p x y := by
  apply Classical.byContradiction
  intro none
  have bad : ∀ x ∈ pool, ∃ y, ¬ p x y :=
    fun x hx => Classical.not_forall.mp fun all => none ⟨x, hx, all⟩
  obtain ⟨tests, hits⟩ := collect bad
  obtain ⟨x, hx, wins⟩ := h tests
  obtain ⟨y, hy, loses⟩ := hits x hx
  exact loses (wins y hy)

def image (A : Y → Z) (x : Z) : Prop := ∃ y, A y = x

variable (A : Y → W → Z) (B : X → W → Z)

-- Only the finite data in these three lists are inspected.
def Passes (pool : List X) (tests : List Y) (inputs : List W) : Prop :=
  ∃ x ∈ pool, ∀ y ∈ tests, ∃ w ∈ inputs, A y w ≠ B x w

instance [DecidableEq Z] (pool : List X) (tests : List Y) (inputs : List W) :
    Decidable (Passes A B pool tests inputs) := by
  unfold Passes
  infer_instance

theorem pool_iff (pool : List X) :
    (∀ tests, ∃ inputs, Passes A B pool tests inputs) ↔
      ∃ x ∈ pool, ¬ image A (B x) := by
  constructor
  · intro h
    have beats : ∀ tests : List Y, ∃ x ∈ pool, ∀ y ∈ tests, A y ≠ B x := by
      intro tests
      obtain ⟨_, x, hx, win⟩ := h tests
      refine ⟨x, hx, fun y hy eq => ?_⟩
      obtain ⟨w, _, differs⟩ := win y hy
      exact differs (congrFun eq w)
    obtain ⟨x, hx, all⟩ := compact (p := fun x y => A y ≠ B x) beats
    exact ⟨x, hx, fun ⟨y, same⟩ => all y same⟩
  · rintro ⟨x, hx, miss⟩ tests
    have diff : ∀ y ∈ tests, ∃ w, A y w ≠ B x w :=
      fun y _ => Classical.not_forall.mp fun eq => miss ⟨y, funext eq⟩
    obtain ⟨inputs, covers⟩ := collect diff
    exact ⟨inputs, x, hx, covers⟩

theorem separation_iff (incl : ∀ f, image A f → image B f) :
    image A ≠ image B ↔ ∃ pool, ∀ tests, ∃ inputs, Passes A B pool tests inputs := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro none
    apply ne
    funext f
    apply propext
    refine ⟨incl f, ?_⟩
    rintro ⟨x, rfl⟩
    exact Classical.byContradiction fun miss =>
      none ⟨[x], (pool_iff A B _).mpr ⟨x, List.mem_singleton_self x, miss⟩⟩
  · rintro ⟨pool, h⟩ eq
    obtain ⟨x, _, miss⟩ := (pool_iff A B pool).mp h
    exact miss (eq.symm ▸ show image B (B x) from ⟨x, rfl⟩)

end FinitePool
