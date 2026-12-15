import Audit.BookSolidaryCutsCross
namespace Obligations.Audit.BookSolidaryCuts
open BookChoiceGroups BookDefence PluralObligation
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option quotPrecheck false

def nominal : BookMatrix.Vector 3 := fun j => if j = 0 then 8 else 6

def source : BookSharedMatrix.Entry 3 1 :=
  let story := {BookElectionCourse.scene with notices :=
    [⟨BookSlot.hour,⟨.notice .creditor (.received 3),false⟩⟩]}
  ⟨(BookQueuePeriods.basic,story),
    ⟨some false,BookJointBasis.agreed,BookJointBasis.ordinary⟩,fun j _ => if j = 0 then 8 else 0⟩

def trace : List (Action 3) :=
  [.money (.demand 0 20),.money (.judgment 0 20),.money (.satisfied 0 8),
   .personal 0 .periodExpires,.personal 0 .limitationPleaded,.periodOpen 0,
   .common true,.common false]

def ask (d : Nat) (j : Fin 3) (gs : List (Fin 3)) : Question 3 3 :=
  ⟨d,⟨j,12,gs.map fun a => ⟨j,a⟩⟩,none⟩

def series : Series 3 3 1 :=
  ⟨⟨by decide,fun _ => {},false⟩,trace,fun _ => {ask 3 2 [0,1,2] with expected := some false},
    fun _ _ => true,fun _ => false,fun _ => false⟩

def only (a : Fin 3) := ask 3 1 [a]
def grants (gs : List (Fin 3)) : Requests 3 3 := ⟨gs.map only,[]⟩

variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] source [] true (12,15) none none 3 nominal series
local notation "Run" => check 15 (exampleFile 6)
  none Bill single [] [] source [] true (12,15) none none 3 nominal series

theorem examples105 :
    Sheet (noneAsked 3 3) ∧ Sheet (grants [0,1]) ∧ Sheet (grants [1,2]) ∧
    Sheet (grants [0,2]) ∧ ¬ Sheet (grants [0,1,2]) ∧
    (Run (addQuery (only 0) true) && Run (addQuery (only 0) false)) = true ∧
    remaining 20 series 2 = 20 ∧ remaining 20 series 3 = 12 ∧
    ([4,5,6,7,8].map fun d => base 20 series (ask d 0 [])) = [true,false,true,false,true] ∧
    ([4,5,6,7,8].map fun d => base 20 series (ask d 1 [])) = [true,true,true,false,true] := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (∃ v w, agrees 20 series v ∧ agrees 20 series w ∧ claim 20 series v (only 0) ∧
      ¬ claim 20 series w (only 0)) ∧
    sumMembers 3 (fun j => source.paid j 0) + remaining 20 series trace.length = 20 ∧
    BookDemand.valid (opening 3 20) (entries series 5 ++ BookDemand.sendTo [0,1,2] 12) ∧
    ((PC.result 20 (update (current series 4) (.personal 0 .limitationPleaded)) (entries series 4)).passes 1 12 ↔
      (PC.result 20 (current series 4) (entries series 4)).passes 1 12) := by
  obtain ⟨ok,_,_,_,_,split,_⟩ := examples105 part objected intact yes seq
  refine ⟨?_,?_,?_,?_⟩
  · exact (gap105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      source [] true (12,15) none none 3 nominal series ok (only 0)).mp split
  · exact total105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      source [] true (12,15) none none 3 nominal series _ ok source (by simp)
  · exact (assess105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
      source [] true (12,15) none none 3 nominal series _ ok 5 0 [1,2] 12).mpr (by decide)
  exact individual105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    source [] true (12,15) none none 3 nominal series ok 4 0 1 (by decide) .limitationPleaded 12

end Obligations.Audit.BookSolidaryCuts
