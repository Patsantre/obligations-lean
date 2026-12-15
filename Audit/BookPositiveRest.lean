import Audit.BookSetoffIntakeDiagnosis
import Audit.AssignedExecution
namespace Obligations.Audit.BookPositive
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookExit hiding t
variable (f : Finale P) (r : Profile)
local notation "A" => f.account
local notation "V" => f.provider
local notation "E" => f.vote
local notation "T" => BookExit.t f.account
set_option maxHeartbeats 600000


structure Ready : Prop where
  priority : (race A f.rival).supported (BookExit.t A 8) (BookExit.t A 9)
  held : holding A V f.rival 3 V
  outside : V ≠ f.account.key.debtor
  accord : BookExit.check A (BookExit.reading r) f.part
  released : releaseCheck A f.objected f.intact
  changedDebt : ∃ z, changed A V E z
  consent : ∃ b, (deed A V E).continues (instrument A V) (BookExit.t A 6) = .ok b
  first : MaintenanceConsistency.due (support A).history (BookExit.t A 1).day .first = .ok f.account.rest
  second : MaintenanceConsistency.due (support A).history (BookExit.t A 1).day .second = .ok 3
  diff : f.account.due - f.account.rest = 3
  contract : (risk A).contractAmount (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.due
  award : (risk A).awarded (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.due
  balance : (risk A).balance (BookExit.t A 4) (BookExit.t A 6) = .ok f.account.rest


def testRest :=
  raceTest f &&
  holdTest f && decide (V ≠ f.account.key.debtor) &&
  accordTest f r && releaseTest f && changeTest f &&
  anySuccess ((deed A V E).continues (instrument A V) (T 6)) &&
  decide ((MaintenanceConsistency.due (support A).history (T 1).day .first).toOption = some f.account.rest ∧
    (MaintenanceConsistency.due (support A).history (T 1).day .second).toOption = some 3 ∧
    f.account.due - f.account.rest = 3 ∧
    ((BookExit.risk A).contractAmount (T 4) (T 6)).toOption = some f.account.due ∧
    ((BookExit.risk A).awarded (T 4) (T 6)).toOption = some f.account.due ∧
    ((BookExit.risk A).balance (T 4) (T 6)).toOption = some f.account.rest)

theorem rest_exact : testRest f r = true ↔ Ready f r := by
  simp only [testRest,Bool.and_eq_true,decide_eq_true_iff,ok_option,Intake.race_exact,hold_exact,
    Intake.accord_exact,Intake.release_exact,change_exact,any_exact,and_assoc]
  constructor
  · rintro ⟨a,c,d,e,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,c,d,e,g,h,i,j,k,l,m,n,o⟩
  intro z
  exact ⟨z.priority,z.held,z.outside,z.accord,z.released,z.changedDebt,z.consent,
    z.first,z.second,z.diff,z.contract,z.award,z.balance⟩


theorem prior_exact : FinalOK f r ↔ Ready f r ∧
    f.notice.active.limitationExpired.atTime f.date = some true := by
  constructor
  · rintro ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩
    exact ⟨⟨a,c,d,e,g,h,i,j,k,l,m,n,o⟩,b⟩
  rintro ⟨⟨a,c,d,e,g,h,i,j,k,l,m,n,o⟩,b⟩
  exact ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩

def ordinary (k : FinalKey) := k ≠ .posting ∧ k ≠ .bar

theorem admissible (t : Terms) (ok : Ready f r) (i : FinalKey) (h : ordinary i) :
    (finalCell P i).model.admissible (finalRequest f t r i) := by
  cases i
  · change (BookExit.t A 6).before (BookExit.t A 1) = false
    simp [Moment.before,BookExit.t]; omega
  · exact ok.priority
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact False.elim (h.1 rfl)
  · exact False.elim (h.2 rfl)
  · trivial
  · obtain ⟨z,run,_⟩ := ok.held
    exact ⟨z,run⟩
  · trivial
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
end Obligations.Audit.BookPositive
