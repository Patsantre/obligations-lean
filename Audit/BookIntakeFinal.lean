import Audit.BookIntakeRace
import Audit.BookIntakeAccord
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open BookExit hiding t
variable (f : Finale Party) (r : Profile)
local notation "A" => f.account
local notation "V" => f.provider
local notation "E" => f.vote
local notation "T" => BookExit.t f.account
set_option maxHeartbeats 600000

def finalTest :=
  raceTest f && decide (f.notice.active.limitationExpired.atTime f.date = some true) &&
  holdTest f && decide (V ≠ f.account.key.debtor) &&
  accordTest f r && releaseTest f && changeTest f &&
  anySuccess ((deed A V E).continues (instrument A V) (T 6)) &&
  decide ((MaintenanceConsistency.due (support A).history (T 1).day .first).toOption = some f.account.rest ∧
    (MaintenanceConsistency.due (support A).history (T 1).day .second).toOption = some 3 ∧
    f.account.due - f.account.rest = 3 ∧
    ((BookExit.risk A).contractAmount (T 4) (T 6)).toOption = some f.account.due ∧
    ((BookExit.risk A).awarded (T 4) (T 6)).toOption = some f.account.due ∧
    ((BookExit.risk A).balance (T 4) (T 6)).toOption = some f.account.rest)

theorem final_exact : finalTest f r = true ↔ FinalOK f r := by
  simp only [finalTest,Bool.and_eq_true,decide_eq_true_iff,ok_option,Intake.race_exact,hold_exact,
    accord_exact,release_exact,change_exact,any_exact,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩
    exact ⟨a,b,c,d,e,g,h,i,j,k,l,m,n,o⟩
  intro z
  exact ⟨z.priority,z.expires,z.held,z.outside,z.accord,z.released,z.changedDebt,z.consent,
    z.first,z.second,z.diff,z.contract,z.award,z.balance⟩

end Obligations.Audit.BookFill.Intake
