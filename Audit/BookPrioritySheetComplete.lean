import Audit.BookPrioritySheetReasons
namespace Obligations.Audit.BookPrioritySheet
open BookChoiceGroups BookRemedies
open BookRemedyRegister (exampleFile)
open PersonalLiquidationConsistency (Sequence)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable (part objected intact yes : Bool) (seq : Sequence) (delta : Int)
variable (f : File) (g : Option Pick) (a : Account) (m : Menu)
variable (mail : BookChoiceGroups.Mail) (gs : Grants) (x : Facts) (xs : List Facts)

def explained :=
  (∃ y z, joint x.1 part objected intact yes seq delta f g a y z m mail gs (family x xs)) ∧
  ∃ r, ∀ w ∈ x :: xs, justified w r

def audit := passes delta f g a m mail gs x xs && sameReasons x xs

theorem audit105 : audit delta f g a m mail gs x xs = true ↔
    explained part objected intact yes seq delta f g a m mail gs x xs := by
  rw [audit,Bool.and_eq_true,decision105 part objected intact yes seq,traceExact,explained]

theorem pair105 :
    explained part objected intact yes seq delta f g a m mail gs x xs ↔
      explained part objected intact yes seq delta f g a m mail gs x [] ∧
      ∀ w ∈ xs, explained part objected intact yes seq delta f g a m mail gs x [w] := by
  simp only [← audit105,audit,passes,unanimous,sameReasons,Bool.and_eq_true,List.all_eq_true]
  simp
  constructor
  · rintro ⟨⟨h,all⟩,why⟩
    exact ⟨h,fun w mem => ⟨⟨h,all w mem⟩,why w mem⟩⟩
  exact fun ⟨h,all⟩ => ⟨⟨h,fun w mem => (all w mem).1.2⟩,fun w mem => (all w mem).2⟩

def displacedSpecial : Facts := (⟨true,false,false⟩,⟨false,false,true,false⟩)
def displacedNature : Facts := (⟨false,true,false⟩,⟨false,false,false,true⟩)
def clear : Facts := (⟨false,false,false⟩,⟨false,false,false,false⟩)
def permitted : Facts := (⟨false,false,true⟩,clear.2)

local notation "Test" => explained part objected intact yes seq 15 (exampleFile 6) none Bill single [] []

theorem distinction105 :
    (∃ y z, joint displacedSpecial.1 part objected intact yes seq 15 (exampleFile 6) none Bill
      y z single [] [] (family displacedSpecial [displacedNature])) ∧
    ¬ Test displacedSpecial [displacedNature] ∧ Test clear [] ∧ Test permitted [] ∧
    ¬ (∃ y z, joint clear.1 part objected intact yes seq 15 (exampleFile 6) none Bill
      y z single [] [] (family clear [permitted])) := by
  simp only [← audit105,← decision105]
  decide

end Obligations.Audit.BookPrioritySheet
