import Audit.BookElectionCourseCross
namespace Obligations.Audit.BookElectionCourse
open BookChoiceGroups BookSlot BookStart
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option quotPrecheck false




def course : Course := ⟨1,2,some 3,some 5,by decide,by simp,by simp⟩
def demand : Row Bool := ⟨hour,⟨.notice .creditor (.received 3),true⟩⟩
def scene : Story := ⟨course,20,by decide,.debtor,[demand],hour,hour,true⟩
def varying : Version := (BookQueuePeriods.basic,scene)
def fixed : Version := (BookQueuePeriods.basic,{scene with expressesChoice := false})
def duplicate : Version := (BookQueuePeriods.initial,{fixed.2 with notices := [demand,demand]})
def both : Version := (BookQueuePeriods.basic,{scene with course :=
  ⟨1,2,some 2,some 5,by decide,by simp,by simp⟩})
def other : Version := (BookQueuePeriods.basic,{scene with holder := .thirdParty})
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => fun i j => shared part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none









local notation "Agree" => fun i j => unanimous part objected intact yes seq 15 (exampleFile 6)
  none Bill single [] [] i j true (12,15) none

theorem examples105 :
    (Sheet) varying [] ∧ ¬ (Agree) varying [] ∧ (Agree) fixed [duplicate] ∧
    (Agree) both [] ∧ ¬ (Sheet) both [varying] ∧
    choices varying (some 2) = [(2,false)] ∧ choices varying (some 3) = [(3,true)] ∧
    choices both (some 2) = [(2,true),(2,false)] ∧ choices both (some 3) = [(2,true)] ∧
    choices other (some 2) = [(3,true)] ∧
    (report varying).2.1 .byDeadline 5 = .claimMain ∧
    (report varying).2.1 .lateAllowed 3 = .replacing ∧
    (report varying).2.1 .lateAllowed 5 = .discharged := by
  simp only [← agreement105,← decision105]
  decide

theorem boundary105 :
    ¬ (Agree) varying [] ∧ (Agree) fixed [duplicate] ∧
    (report fixed).2.1 .byDeadline 5 = .claimMain ∧
    ((report fixed).2.1 .lateAllowed 5 ≠ .claimMain ↔
      ∃ b, duplicate.2.course.start = some b ∧ b ≤ 5) := by
  obtain ⟨_,no,good,_⟩ := examples105 part objected intact yes seq
  refine ⟨no,good,?_⟩
  exact late105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] []
    fixed [duplicate] true (12,15) none good.1 duplicate (by simp) (some 3) (3,true)
    ((permitsExact fixed (some 3) (3,true)).mpr ⟨by decide,(allowed (fixed,some 3) (3,true)).mpr (by decide)⟩) rfl (by decide) 5 (by decide)

end Obligations.Audit.BookElectionCourse
