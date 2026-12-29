import Adaptive
import TwoWords
import FixedInputs
import Lookup
import FiniteTests
import Arithmetic
import Prefix
import Enumeration

/- Kernel-checked examples. A failed assertion prevents the project from building. -/
namespace Checks
open Clocked

def immediate : Row := ⟨[.accept], [.reject], [.accept]⟩
def fork : Row := ⟨[.reject, .accept], [], []⟩
def firstBit : Deterministic := ⟨⟨[immediate], 0, 0⟩, by decide⟩
def emptyLanguage : Deterministic := ⟨⟨[], 0, 0⟩, by decide⟩

theorem empty_word : evalD firstBit [] = true := by decide
theorem read_zero : evalD firstBit [false, true] = false := by decide
theorem read_one : evalD firstBit [true, false] = true := by decide
theorem empty_code : evalD emptyLanguage [] = false := by decide
theorem two_choices : ¬ (Machine.mk [fork] 0 0).deterministic := by decide
theorem accepting_branch : run [fork] 1 0 (Tape.start []) = true := by decide
theorem no_choices : run [fork] 1 0 (Tape.start [true]) = false := by decide
theorem timeout : run [immediate] 0 0 (Tape.start []) = false := by decide
theorem missing_state : run [immediate] 1 9 (Tape.start []) = false := by decide

def moveOnce : Row :=
  ⟨[.step (some true) .left 1], [.step none .right 1], [.step (some false) .stay 1]⟩
theorem one_step_short : run [moveOnce, immediate] 1 0 (Tape.start [false, true]) = false := by decide
theorem move_right : run [moveOnce, immediate] 2 0 (Tape.start [false, true]) = true := by decide
theorem stay_overwrite : run [moveOnce, immediate] 2 0 (Tape.start [true]) = false := by decide
theorem move_left : run [moveOnce, immediate] 2 0 (Tape.start []) = true := by decide
theorem left_round_trip : (((Tape.start []).writeMove (some true) .left).writeMove none .right).read =
    some true := by decide

theorem pool_win : Passes [firstBit.val] [emptyLanguage] [[true]] := by decide
theorem pool_missing_word : ¬ Passes [firstBit.val] [emptyLanguage] [[false]] := by decide
theorem pool_matching_opponent : ¬ Passes [firstBit.val] [firstBit] [[false], [true]] := by decide
theorem empty_pool : ¬ Passes [] [] [] := by decide
theorem empty_tests : Passes [firstBit.val] [] [] := by decide

open Clocked.Lookup
theorem cutoff_empty : evalD (cutoff 0 (fun _ => true)) [] = true := by decide
theorem cutoff_overflow : evalD (cutoff 1 (fun _ => true)) [true, false] = false := by decide
theorem cutoff_yes : evalD (cutoff 2 (fun w => decide (w = [true, false]))) [true, false] = true :=
  by decide
theorem cutoff_no : evalD (cutoff 2 (fun w => decide (w = [true, false]))) [false, true] = false :=
  by decide

open FiniteTests
theorem singleton_win : Window singleton singleton 4 3 4 := by decide
theorem singleton_covered : ¬ Window singleton singleton 3 3 4 := by decide
theorem no_candidates : ¬ Window singleton singleton 0 0 0 := by decide
theorem no_challenges : Window singleton singleton 1 0 0 := by decide

theorem machine_roundtrip : decode (encode firstBit.val) = firstBit.val := by decide
theorem deterministic_roundtrip : decodeD (encode firstBit.val) = firstBit := by decide
theorem branching_roundtrip : decode (encode ⟨[moveOnce, fork], 2, 3⟩) = ⟨[moveOnce, fork], 2, 3⟩ :=
  by decide
theorem index_order : index [true, false] = 4 := by decide
theorem word_order : word 4 = [true, false] := by decide
theorem numeric_empty : ¬ Arithmetic.Test 0 0 0 := by decide
theorem numeric_vacuous : Arithmetic.Test 1 0 0 := by decide
theorem numeric_match : ¬ Arithmetic.Test 4 4 4 := by decide

theorem scan_one : evalD Prefix.scan [false, false, true] = true := by decide
theorem scan_zeros : evalD Prefix.scan [false, false, false] = false := by decide
theorem scan_clock : Prefix.scan.val.clock (Prefix.probe 20 true) = 22 := by decide
theorem delay_first : Challenges.delay (fun i b => i + b) 0 = 5 := by decide
theorem before_delay : Window (Challenges.slow (fun i b => i + b)) Challenges.fast 2 4 1 := by decide
theorem after_delay : ¬ Window (Challenges.slow (fun i b => i + b)) Challenges.fast 2 6 1 := by decide

open Clocked.Threshold
theorem four_vs_three : Fixed 4 3 2 := (fixed_iff _ _ _).mpr (by decide)
theorem three_vs_three : ¬ Fixed 3 3 20 :=
  fun h => (Nat.lt_irrefl _) ((fixed_iff _ _ _).mp h).1
theorem too_few_words : ¬ Fixed 10 4 2 :=
  fun h => (by decide : ¬ 4 < 2 ^ 2) ((fixed_iff _ _ _).mp h).2
theorem no_opponents : Fixed 1 0 0 := (fixed_iff _ _ _).mpr (by decide)
theorem no_pool : ¬ Fixed 0 0 0 :=
  fun h => (Nat.lt_irrefl _) ((fixed_iff _ _ _).mp h).1

open Clocked.Adaptive
theorem fixed_five_vs_four : ¬ Fixed 5 4 2 :=
  fun h => (by decide : ¬ 4 < 2 ^ 2) ((fixed_iff _ _ _).mp h).2
theorem adaptive_five_vs_four : CanWin 5 4 2 :=
  (extra_iff (by decide) (by decide)).mpr (by decide)
theorem one_word_fails : ¬ CanWin 5 4 1 :=
  fun h => (by decide : ¬ 2 ≤ 1) (need_two (by decide) h)
theorem two_vs_two : CanWin 2 2 2 ↔ P ≠ NP :=
  tight_iff (by decide) (by decide) (by decide)

end Checks
