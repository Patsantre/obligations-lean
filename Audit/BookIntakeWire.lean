import Audit.BookIntakeCounter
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

deriving instance DecidableEq for WireConsistency.Reading
def clockTest :=
  decide (d.file.wires.reading = BookWires.reading R ∧
    (∀ i, (d.sales.contract i).dueDay = CalendarPaymentInterest.dueDay
      (calendarCase d.file.contract (BookWires.principal d.file.wires.opening.debt)) i) ∧
    d.sales.first.security = d.file.contract.firstSecurity ∧ d.sales.second.security = d.file.contract.secondSecurity)

theorem clock_exact : clockTest d = true ↔ BookWires.aligned W d.file.contract R := by
  simp only [clockTest,decide_eq_true_iff]
  rfl

def wiresTest :=
  clockTest d &&
  !(d.file.wires.rows.any fun x => (WireConsistency.legalDay x.wire d.file.wires.reading).isNone) &&
  decide (d.file.wires.ruble = d.file.interest.currency ∧
    (d.file.wires.opening.debt d.file.interest.side).delayInterest = 0 ∧
    BookWires.once (d.file.wires.rows.map WireBook.Entry.id) = true) &&
  d.file.wires.rows.all (fun x => !(d.file.interest.file.receipts.any (fun receipt => receipt.id == x.id)))

theorem wires_exact : wiresTest d = true ↔ BookWires.inScope W d.file.contract H R d.file.interest := by
  simp only [wiresTest,Bool.and_eq_true,clock_exact,decide_eq_true_iff,List.all_eq_true,
    Bool.not_eq_true,BookWires.inScope,BookWires.route,and_assoc]
  cases d.file.wires.rows.any (fun x => (WireConsistency.legalDay x.wire d.file.wires.reading).isNone) <;> simp

end Desk

end Obligations.Audit.BookFill.Intake
