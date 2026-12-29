import Lookup
import FiniteTests
import Arithmetic

/- Kernel-checked examples. A failed assertion prevents the project from building. -/
namespace Checks
open Clocked

def immediate : Row := ⟨[.accept], [.reject], [.accept]⟩
def fork : Row := ⟨[.reject, .accept], [], []⟩
def firstBit : Deterministic := ⟨⟨[immediate], 0, 0⟩, by decide⟩
def emptyLanguage : Deterministic := ⟨⟨[], 0, 0⟩, by decide⟩

example : evalD firstBit [] = true := by decide
example : evalD firstBit [false, true] = false := by decide
example : evalD firstBit [true, false] = true := by decide
example : evalD emptyLanguage [] = false := by decide
example : ¬ (Machine.mk [fork] 0 0).deterministic := by decide
example : run [fork] 1 0 (Tape.start []) = true := by decide
example : run [fork] 1 0 (Tape.start [true]) = false := by decide
example : run [immediate] 0 0 (Tape.start []) = false := by decide
example : run [immediate] 1 9 (Tape.start []) = false := by decide

def moveOnce : Row :=
  ⟨[.step (some true) .left 1], [.step none .right 1], [.step (some false) .stay 1]⟩
example : run [moveOnce, immediate] 1 0 (Tape.start [false, true]) = false := by decide
example : run [moveOnce, immediate] 2 0 (Tape.start [false, true]) = true := by decide
example : run [moveOnce, immediate] 2 0 (Tape.start [true]) = false := by decide
example : run [moveOnce, immediate] 2 0 (Tape.start []) = true := by decide
example : (((Tape.start []).writeMove (some true) .left).writeMove none .right).read =
    some true := by decide

example : Passes [firstBit.val] [emptyLanguage] [[true]] := by decide
example : ¬ Passes [firstBit.val] [emptyLanguage] [[false]] := by decide
example : ¬ Passes [firstBit.val] [firstBit] [[false], [true]] := by decide
example : ¬ Passes [] [] [] := by decide
example : Passes [firstBit.val] [] [] := by decide

open Clocked.Lookup
example : evalD (cutoff 0 (fun _ => true)) [] = true := by decide
example : evalD (cutoff 1 (fun _ => true)) [true, false] = false := by decide
example : evalD (cutoff 2 (fun w => decide (w = [true, false]))) [true, false] = true :=
  by decide
example : evalD (cutoff 2 (fun w => decide (w = [true, false]))) [false, true] = false :=
  by decide

open FiniteTests
example : Window singleton singleton 4 3 4 := by decide
example : ¬ Window singleton singleton 3 3 4 := by decide
example : ¬ Window singleton singleton 0 0 0 := by decide
example : Window singleton singleton 1 0 0 := by decide

example : decode (encode firstBit.val) = firstBit.val := by decide
example : decodeD (encode firstBit.val) = firstBit := by decide
example : decode (encode ⟨[moveOnce, fork], 2, 3⟩) = ⟨[moveOnce, fork], 2, 3⟩ :=
  by decide
example : index [true, false] = 4 := by decide
example : word 4 = [true, false] := by decide
example : ¬ Arithmetic.Test 0 0 0 := by decide
example : Arithmetic.Test 1 0 0 := by decide
example : ¬ Arithmetic.Test 4 4 4 := by decide

end Checks
