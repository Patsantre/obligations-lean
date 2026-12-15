import Audit.BookIntakeUse
import Audit.BookIntakeLoss
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace Desk
open PaymentAllocation DesignatedPayment BookRevaluation BookPayments
variable {Bank : Type} [DecidableEq Bank] (d : Till Party Bank)
local notation "G" => d.file
local notation "C" => d.cash
local notation "W" => d.file.wires
local notation "H" => d.file.horizon
local notation "R" => d.file.profile
local notation "X" => d.file.first
local notation "Q" => BookRevaluation.docket d.file d.days
set_option maxHeartbeats 600000

def lossTest :=
  let q := Q
  capTest q.interest.cut q.interest.knownThrough (BookLoss.assessment q d.file.limit).history &&
  faultTest q d.file.conduct &&
  decide ((BookLoss.baseline q).history.creditorConduct = [d.file.conduct.review] ∧
    d.file.original.file = BookLoss.beforeReview q) &&
  damageTest d.file.original d.file.horizon.cut d.file.horizon.known

def booked := BookCash.journal G C d.after = .ok d.days

theorem books_exact : accountingTest d = true ∧ lossTest d = true ∧ booked d ↔
    BookCash.inputs G C d.before d.after d.days := by
  simp only [accountingTest,bookTest,periodTest,lossTest,Bool.and_eq_true,ok_option,decide_eq_true_iff,
    wires_exact,use_exact,mark_exact,court_exact,cap_exact,fault_exact,damage_exact,booked,
    BookCash.inputs,BookRevaluation.conditions,and_assoc]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,s⟩
    exact ⟨a,b,s,c,e,f,g,h,i,j,k,l,m,n,o,p,q⟩
  rintro ⟨a,b,s,c,e,f,g,h,i,j,k,l,m,n,o,p,q⟩
  exact ⟨a,b,c,e,f,g,h,i,j,k,l,m,n,o,p,q,s⟩

end Desk
end Obligations.Audit.BookFill.Intake
