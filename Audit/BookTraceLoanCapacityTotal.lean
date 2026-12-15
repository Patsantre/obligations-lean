import Audit.BookTraceLoanCapacityLoss
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Linked
open BookBands Security Surety
variable (out : PostedPayments String Party) (m : Moment) (day : Nat)

variable (l : Loan String Party) (b : Tranche)
local notation "value" => fun f => portion l day m b f false
local notation "lines" => line l day m b
local notation "short" => summaryOf out m day

variable (bs : List Tranche)
local notation "allLines" => List.bind bs (tranche l day m)
def lostTotal := cost (loss out m day l) bs
def grossTotal := cost (gross m day l) bs

theorem balance_total : available (short allLines) + lostTotal out m day l bs = grossTotal m day l bs := by
  rw [available_bind]
  unfold lostTotal grossTotal
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [cost]
    have h := accounting out m day l x
    omega

theorem gross_bound (active : m.day ≤ day) : upperTotal l day m bs ≤ grossTotal m day l bs := by
  unfold upperTotal grossTotal
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (high l day m x active) ih

theorem ordered_total : lowerTotal l day m bs ≤ upperTotal l day m bs := by
  unfold lowerTotal upperTotal
  induction bs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (Nat.le_add_right _ _) ih

open SuretyConsistency
theorem loss_exact (active : m.day ≤ day) (plain : ∀ g ∈ l.filings, ordinary g) (cap : Nat) :
    (∀ n, min cap (lowerTotal l day m bs) ≤ n → n ≤ min cap (upperTotal l day m bs) →
      Witness filingModel (docket out m day cap allLines) n) ↔
    lostTotal out m day l bs ≤ grossTotal m day l bs - min cap (upperTotal l day m bs) := by
  have bal := balance_total out m day l bs
  have enough := gross_bound m day l bs active
  have ord := ordered_total m day l bs
  have low := aggregate_floor l day m bs out active plain
  unfold available at bal
  constructor
  · intro h
    have top := ((BookChronology.range ..).mp (h (min cap (upperTotal l day m bs))
      (by omega) (Nat.le_refl _))).2
    unfold hi at top
    omega
  intro nOK n left right
  apply (BookChronology.range ..).mpr
  unfold lo hi
  omega
end Linked

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
