import Audit.BatchScheduleArchive
import Audit.BatchSettlementTests

namespace Obligations.Audit.BatchTimelineTests
open Consistency Composition BatchTimeline BatchPayments BatchSettlementTests BatchLiabilityTests
open BatchFieldTests (archive one)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def middle : Event String := ⟨⟨4,24⟩,pay (.atPayment .first) 600⟩
def answer := line 600 0 100 1000 0
def updated := write start middle answer

theorem first_run : applyOne notices start middle = some answer := by rfl

private def extract {α ε : Type} (x : Except ε α)
    (_h : (match x with | .ok _ => true | .error _ => false) = true) : α :=
  match x with
  | .ok a => a
  | .error _ => False.elim (by contradiction)

noncomputable def last := extract (Setoff.evaluate updated notices seen) rfl

theorem totals : last.applied "А" = 300 ∧ last.applied "Б" = 100 ∧
    last.book.remaining query.key seen seen = .ok 0 := by exact ⟨rfl,rfl,rfl⟩

def revised : Delay.Case String String :=
  {schedule := {history.schedule with paid := [⟨middle.stamp,600⟩]},
   ends := [⟨terms.ref,"зачёт/1/А/0",⟨1,0⟩,⟨0,300⟩,.otherDischarge,.decided true seen⟩,
            ⟨terms.ref,"зачёт/1/Б/0",⟨1,0⟩,⟨900,1000⟩,.otherDischarge,.decided true seen⟩]}

theorem posted : last.book.history query.key seen seen = .ok revised := by rfl
def rounded : BatchIdentityFields.Archive String :=
  {archive with terms := fun r => {(archive.terms r) with rounding := .agreedHalfUp}}
def fresh := BatchScheduleArchive.archive rounded updated
def request := BatchIdentityFields.queries fresh one ()
noncomputable def revisedAccount := extract (revised.bindAccount request.terms) rfl
noncomputable def assessed := extract (revisedAccount.accrued seen seen) rfl
noncomputable def info : BatchLiability.History String :=
  ⟨revisedAccount,file,assessed,⟨20,0,0,0⟩,[],[],[]⟩

theorem charges : assessed.amount = 2 := by rfl
theorem valid : BatchParagraphs.Valid request seen info :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Obligations.Audit.BatchTimelineTests
