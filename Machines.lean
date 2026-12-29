import FinitePool

/- Clocked, single-tape Turing machines with a two-way infinite tape.
   The initial state is 0. Every transition, including acceptance, costs one
   step. Expired clocks, absent states and empty choice lists reject. -/
namespace Clocked

abbrev Word := List Bool
abbrev Language := Word → Bool
abbrev Symbol := Option Bool  -- none is blank

inductive Direction where
  | left | stay | right
  deriving DecidableEq, Repr

-- The left stack is nearest first. The right stack starts at the head.
-- Missing cells on both sides are blank.
structure Tape where
  left : List Symbol
  right : List Symbol
  deriving DecidableEq, Repr

def Tape.start (w : Word) : Tape := ⟨[], w.map some⟩
def Tape.read (t : Tape) : Symbol := t.right.headD none

def Tape.writeMove (t : Tape) (s : Symbol) : Direction → Tape
  | .left  => ⟨t.left.tail, t.left.headD none :: s :: t.right.tail⟩
  | .stay  => ⟨t.left, s :: t.right.tail⟩
  | .right => ⟨s :: t.left, t.right.tail⟩

inductive Action where
  | accept
  | reject
  | step (write : Symbol) (direction : Direction) (next : Nat)
  deriving DecidableEq, Repr

structure Row where
  blank : List Action
  zero : List Action
  one : List Action
  deriving DecidableEq, Repr

def Row.actions (r : Row) : Symbol → List Action
  | none => r.blank
  | some false => r.zero
  | some true => r.one

structure Machine where
  code : List Row
  coefficient : Nat
  degree : Nat
  deriving DecidableEq, Repr

def Machine.deterministic (m : Machine) : Prop :=
  ∀ r ∈ m.code, r.blank.length ≤ 1 ∧ r.zero.length ≤ 1 ∧ r.one.length ≤ 1

instance (m : Machine) : Decidable m.deterministic := by
  unfold Machine.deterministic
  infer_instance

abbrev Deterministic := {m : Machine // m.deterministic}

def Machine.clock (m : Machine) (w : Word) : Nat :=
  (m.coefficient + 1) * (w.length + 1) ^ m.degree

-- The bound applies separately to each branch. The interpreter checks
-- whether at least one branch accepts within it.
def run (code : List Row) : Nat → Nat → Tape → Bool
  | 0, _, _ => false
  | fuel + 1, state, tape =>
    match code[state]? with
    | none => false
    | some r => (r.actions tape.read).any fun
      | .accept => true
      | .reject => false
      | .step s d q => run code fuel q (tape.writeMove s d)

def eval (m : Machine) (w : Word) : Bool := run m.code (m.clock w) 0 (Tape.start w)
def evalD (d : Deterministic) : Language := eval d.val

def P : Language → Prop := FinitePool.image evalD
def NP : Language → Prop := FinitePool.image eval

theorem inclusion (L : Language) : P L → NP L :=
  fun ⟨d, h⟩ => ⟨d.val, h⟩

abbrev Passes := FinitePool.Passes evalD eval

-- Each fixed triple is decidable. The unbounded quantifiers remain essential.
theorem separation_iff :
    P ≠ NP ↔ ∃ pool : List Machine, ∀ tests : List Deterministic,
      ∃ inputs : List Word, Passes pool tests inputs :=
  FinitePool.separation_iff evalD eval inclusion

end Clocked
