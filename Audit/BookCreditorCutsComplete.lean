import Audit.BookCreditorCutsShared
namespace Obligations.Audit.BookCreditorCuts
open BookChoiceGroups PluralObligation SolidaryCreditors BookPriorityClaim
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def due : BookMatrix.Vector 1 := fun _ => 20
def bill : BookSharedMatrix.Entry 1 2 :=
  let story := {BookElectionCourse.scene with
    course := ⟨1,2,some 10,some 12,by decide,by simp,by simp⟩
    notices := [⟨BookSlot.hour,⟨.notice .creditor (.received 10),false⟩⟩]}
  ⟨(BookQueuePeriods.basic,story),
    ⟨some false,BookJointBasis.ordinary,BookJointBasis.agreed⟩,fun _ k => if k = 0 then 20 else 0⟩
def mainLog : Log 2 := [⟨5,.one 0⟩,⟨10,.competing⟩]
def early : Log 2 := [⟨10,.one 0⟩]
def shares : Division 2 20 := Division.equal 2 10
theorem many : 2 ≤ 2 := by decide
def postponed : Terms 2 := ⟨5,fun k => if k = 0 then 12 else 0⟩
def allLater : Terms 2 := ⟨5,fun _ => 12⟩
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] bill [] true (12,15) none none 10 due

theorem examples105 :
    Sheet dates requests mainLog early 0 many shares 20 true ∧
    ¬ Sheet dates requests mainLog early 0 many shares 20 false ∧
    ¬ Sheet dates requests mainLog [⟨10,.one 1⟩] 0 many shares 20 true ∧
    ¬ Sheet dates requests mainLog early 0 many shares 19 true ∧
    Sheet dates requests [] [] 0 many shares 21 false ∧
    ¬ Sheet postponed requests [⟨10,.one 1⟩] [] 0 many shares 20 false ∧
    Sheet allLater requests [⟨10,.free⟩] [] 0 many shares 20 false := by
  simp only [← decision105]
  decide

theorem boundary105 :
    (∀ ds, joint dates requests mainLog early ds → accepted dates true 10 0 ds many 20 20 →
      firstRoute dates ds 10 = .one 0 ∧ direction dates ds 10 = .competing) ∧
    (internal 0 shares [(0,100),(1,6)]).book.remaining = 4 ∧
    (∃ ds, joint dates requests mainLog early ds ∧ accepted dates true 10 0 ds many 20 20 ∧
      (active {dates with deferredUntil := fun k => if k = 1 then 12 else dates.deferredUntil k} ds 10 0 ↔
        active dates ds 10 0)) ∧
    (∃ ds, joint allLater requests [⟨10,.free⟩] [] ds ∧ accepted allLater false 10 0 ds many 20 20 ∧
      ¬ accepted postponed false 10 0 ds many 20 20) := by
  obtain ⟨h,no,_,_,_,_,_⟩ := examples105 part objected intact yes seq
  refine ⟨(gap105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] bill [] true (12,15) none none 10 due dates requests mainLog early 0 many shares 20 h).mp no,?_,separate105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] bill [] true (12,15) none none 10 due dates requests mainLog early 0 many shares 20 true h 1 (by decide) 12,?_⟩
  · exact (balance105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] bill [] true (12,15) none none 10 due dates requests mainLog early 0 many shares 20 true h bill (by simp) [(0,100),(1,6)]).2.2.trans (by decide)
  have x : direction postponed requests 10 = .one 1 := delay.1
  have y : direction allLater requests 10 = .free := delay.2.1
  refine ⟨requests,⟨⟨fun _ m => m,?_⟩,by simp⟩,(paid ..).mpr ⟨.inl y,by decide⟩,?_⟩
  · simp [y]
  intro z
  have w := ((paid ..).mp z).1
  simp [direct,date,x] at w

end Obligations.Audit.BookCreditorCuts
