import Audit.BookRecourseCutsShared
namespace Obligations.Audit.BookRecourseCuts
open BookChoiceGroups BookDefence PluralObligation BookSolidaryCuts
open PersonalLiquidationConsistency (Sequence)
open BookRemedyRegister (exampleFile)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def shares : BookMatrix.Vector 4 := fun _ => 5
def entry : BookSharedMatrix.Entry 4 1 :=
  ⟨source.branch,source.info,fun j _ => if j = 0 then 8 else 0⟩
def record : Series 4 1 0 :=
  ⟨⟨by decide,fun _ => {},false⟩,[.money (.satisfied 0 8)],Fin.elim0,
    fun _ _ => true,fun _ => false,fun _ => false⟩
def row (x y z : Nat) : BookMatrix.Vector 4 :=
  fun j => if j = 0 then 0 else if j = 1 then x else if j = 2 then y else z
def file (vs : List (BookMatrix.Vector 4)) : Case 4 20 :=
  ⟨Division.equal 4 5,0,3,by decide,4,by decide,vs⟩
def loose := file [row 6 6 1]
def left := file [row 7 0 1]
def right := file [row 0 7 1]
def otherPayer : Case 4 20 := ⟨Division.equal 4 5,1,3,by decide,4,by decide,[]⟩
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "Sheet" => shared part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1)
local notation "Run" => check 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1)

theorem examples105 :
    Sheet loose 12 ∧ Sheet left 12 ∧ Sheet right 15 ∧
    ¬ Sheet (file [row 7 0 1,row 0 7 1]) 12 ∧ ¬ Sheet loose 11 ∧
    ¬ Sheet otherPayer 12 ∧ (∀ j, (finalAccount (events record.log) otherPayer 12).claimAmount j = 0) ∧
    (closing (events record.log) 0 15 20).2 = 3 ∧
    fixed loose = false ∧ fixed left = true ∧ allows loose 1 0 = true ∧ allows loose 1 1 = true := by
  simp only [← decision105]
  decide

theorem boundary105 :
    entry.paid left.payer 0 = sumMembers 4 (fun j => entry.paid j 0) ∧
    (∃ b, enough left b ∧ ∀ c, enough left c → cost left c = cost left b) ∧
    (∃ b, enough loose b ∧ b 1 = 1) ∧
    ∃ b, enough left b ∧ sumMembers 4 (cost left b) = 20 := by
  have h := (examples105 part objected intact yes seq).2.1
  refine ⟨payer105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1) left 12 h entry (by simp),?_,?_,?_⟩
  · exact ((fixed105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1) left 12).mp (by decide)).2
  · exact ((amount105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1) loose 12 1 1).mp (by decide)).2
  obtain ⟨b,k,p⟩ := (balance105 part objected intact yes seq 15 (exampleFile 6) none Bill single [] [] entry [] true (12,15) none none 3 shares record (noneAsked 4 1) left 12 h).2
  exact ⟨b,k,(p (row 7 0 1) (by simp [left,file])).1⟩

end Obligations.Audit.BookRecourseCuts
