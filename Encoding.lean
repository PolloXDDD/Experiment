import Machines

/- Self-delimiting binary descriptions. A reader may give a default answer on
   malformed words. Every genuine description must decode and preserve the
   untouched suffix, which lets descriptions compose. -/
namespace Clocked

structure Codec (α : Type) where
  write : α → Word → Word
  read : Word → α × Word
  roundtrip : ∀ x t, read (write x t) = (x, t)

namespace Codec
variable {α β : Type}

def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  write x t := a.write x.1 (b.write x.2 t)
  read t :=
    let (x, s) := a.read t
    let (y, u) := b.read s
    ((x, y), u)
  roundtrip := by
    rintro ⟨x, y⟩ t
    simp [a.roundtrip, b.roundtrip]

def adapt (a : Codec α) (pack : β → α) (unpack : α → β)
    (ok : ∀ x, unpack (pack x) = x) : Codec β where
  write x := a.write (pack x)
  read t := let (v, s) := a.read t; (unpack v, s)
  roundtrip := by
    intro x t
    simp [a.roundtrip, ok]

def bit : Codec Bool where
  write := List.cons
  read t := (t.headD false, t.tail)
  roundtrip := by intros; rfl

def readNat : Word → Nat × Word
  | [] => (0, [])
  | false :: t => (0, t)
  | true :: t => let (n, s) := readNat t; (n + 1, s)

def natural : Codec Nat where
  write n t := List.replicate n true ++ false :: t
  read := readNat
  roundtrip := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, readNat, ih]

def readMany (a : Codec α) : Nat → Word → List α × Word
  | 0, t => ([], t)
  | n + 1, t =>
    let (x, s) := a.read t
    let (xs, u) := readMany a n s
    (x :: xs, u)

theorem read_fold (a : Codec α) (xs : List α) (t : Word) :
    readMany a xs.length (xs.foldr a.write t) = (xs, t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [readMany, a.roundtrip, ih]

def list (a : Codec α) : Codec (List α) where
  write xs t := natural.write xs.length (xs.foldr a.write t)
  read t := let (n, s) := natural.read t; readMany a n s
  roundtrip := by
    intro xs t
    simp [natural.roundtrip, read_fold]

def symbol : Codec Symbol :=
  (pair bit bit).adapt
    (fun s => (s.isSome, s.getD false))
    (fun p => if p.1 then some p.2 else none)
    (by intro s; cases s <;> rfl)

def direction : Codec Direction :=
  (pair bit bit).adapt
    (fun | .left => (false, false) | .stay => (false, true) | .right => (true, false))
    (fun p => if p.1 then .right else if p.2 then .stay else .left)
    (by intro d; cases d <;> rfl)

def action : Codec Action :=
  (pair (pair bit bit) (pair symbol (pair direction natural))).adapt
    (fun
      | .accept => ((false, true), none, .stay, 0)
      | .reject => ((false, false), none, .stay, 0)
      | .step s d q => ((true, false), s, d, q))
    (fun
      | ((false, b), _) => if b then .accept else .reject
      | ((true, _), s, d, q) => .step s d q)
    (by intro a; cases a <;> rfl)

def row : Codec Row :=
  (pair action.list (pair action.list action.list)).adapt
    (fun r => (r.blank, r.zero, r.one))
    (fun (x, y, z) => ⟨x, y, z⟩)
    (by intro r; rfl)

def machine : Codec Machine :=
  (pair row.list (pair natural natural)).adapt
    (fun m => (m.code, m.coefficient, m.degree))
    (fun (c, a, d) => ⟨c, a, d⟩)
    (by intro m; rfl)

end Codec

def encode (m : Machine) : Word := Codec.machine.write m []
def decode (w : Word) : Machine := (Codec.machine.read w).1

@[simp] theorem decode_encode (m : Machine) : decode (encode m) = m := by
  simp [decode, encode, Codec.machine.roundtrip]

def decodeD (w : Word) : Deterministic :=
  if h : (decode w).deterministic then ⟨decode w, h⟩ else ⟨⟨[], 0, 0⟩, by decide⟩

@[simp] theorem decodeD_encode (m : Deterministic) : decodeD (encode m.val) = m := by
  apply Subtype.ext
  simp [decodeD, m.property]

-- Shorter words get smaller indices. The low bit specifies the head.
def index : Word → Nat
  | [] => 0
  | b :: t => 2 * index t + b.toNat + 1

-- Structural recursion keeps small numerical tests reducible in the kernel.
def readWord : Nat → Nat → Word
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 => decide (n % 2 = 1) :: readWord fuel (n / 2)

def word (n : Nat) : Word := readWord n n

theorem read_index (w : Word) (fuel : Nat) (h : index w ≤ fuel) :
    readWord fuel (index w) = w := by
  induction w generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b t ih =>
    rw [index] at h ⊢
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [readWord, Nat.mul_add_mod, Nat.mul_add_div (by decide : 0 < 2)]
      have e := ih fuel (by omega)
      cases b <;> simp [e]

theorem index_read (fuel n : Nat) (h : n ≤ fuel) : index (readWord fuel n) = n := by
  induction fuel generalizing n with
  | zero => have : n = 0 := by omega
            subst n
            rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [readWord, index, ih (n / 2) (by omega)]
      by_cases bit : n % 2 = 1 <;> simp [bit] <;> omega

@[simp] theorem word_index (w : Word) : word (index w) = w :=
  read_index w _ (Nat.le_refl _)

@[simp] theorem index_word (n : Nat) : index (word n) = n :=
  index_read n n (Nat.le_refl _)

theorem index_bounds (w : Word) :
    2 ^ w.length ≤ index w + 1 ∧ index w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b t ih =>
    simp only [List.length_cons, index, Nat.pow_succ] at *
    cases b <;> simp <;> omega
end Clocked
