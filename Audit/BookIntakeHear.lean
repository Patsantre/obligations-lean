import Audit.BookIntakeBookkeeping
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

open Versions.Catalog
open CourtOffsetConsistency

def stamp (a : Hearing Id Party) :=
  (a.ref,a.currency,a.throughTime,stampOf a.assessment)

theorem stamp_exact (a b : Hearing Id Party) : stamp a = stamp b ↔ a = b := by
  cases a
  cases b
  simp [stamp,stamp_eq,and_assoc]

def record {E Y : Type} : Except E Y → E ⊕ Y
  | .error e => .inl e
  | .ok x => .inr x

theorem record_exact {E Y : Type} (a b : Except E Y) : record a = record b ↔ a = b := by
  cases a <;> cases b <;> simp [record]

variable (q : BookSanctions.Case String Party)
def agree :=
  decide (stamp (BookSanctions.hearing Q) = stamp (BookSanctions.hearing q) ∧
    (Q).terms.record = q.terms.record ∧
    record ((BookSanctions.hearing Q).readFiled (BookSanctions.file Q)) =
      record ((BookSanctions.hearing q).readFiled (BookSanctions.file q)))

def deskTest :=
  accountingTest d && lossTest d && earlyTest d &&
  decide (q.reading = R ∧
    WireConsistency.legalDay d.transfer.wire (BookWires.reading R) = some (some d.file.first.day) ∧
    BookRevaluation.row d.transfer d.file.first.day = X) && agree d q

theorem desk_exact : deskTest d q = true ∧ booked d ∧ d.transfer ∈ d.file.wires.rows ↔ TillLink d q := by
  simp only [deskTest,Bool.and_eq_true,early_exact,decide_eq_true_iff,agree,stamp_exact,record_exact,and_assoc]
  constructor
  · rintro ⟨a,b,c,e,f,g,h,i,j,k,l⟩
    exact ⟨⟨e,(books_exact d).mp ⟨a,b,k⟩,c,l,f,g⟩,h,i,j⟩
  rintro ⟨⟨e,good,c,l,f,g⟩,h,i,j⟩
  obtain ⟨a,b,k⟩ := (books_exact d).mpr good
  exact ⟨a,b,c,e,f,g,h,i,j,k,l⟩

end Desk

end Obligations.Audit.BookFill.Intake
