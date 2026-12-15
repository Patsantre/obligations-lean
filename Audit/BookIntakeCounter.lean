import Audit.BookIntakeBankTests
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

instance sides (p : Side → Prop) [Decidable (p .first)] [Decidable (p .second)] : Decidable (∀ i, p i) :=
  decidable_of_iff (p .first ∧ p .second) (by
    constructor
    · intro h i
      cases i
      · exact h.1
      exact h.2
    exact fun h => ⟨h _,h _⟩)

instance both {A : Type} [DecidableEq A] : DecidableEq (Side → A) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) ⟨funext,fun h i => congrFun h i⟩

deriving instance DecidableEq for BookRevaluation.Position, BookWires.Row, PaymentAllocation.Position,
  DesignatedPayment.Charges, DesignatedPayment.Accounts, InterestForUse.Account

def earlyTest :=
  decide (d.file.contract.second.date ≤ d.refusal.day ∧ d.refusal.day < (BookCash.offer G d.refusal).period.first ∧
    d.refusal.day ≤ d.file.horizon.cut.day ∧ d.cash.tender.contract = .first ∧
    (BookWires.collect W d.file.horizon.cut.day d.file.wires.rows).all
      (fun x => decide (x.side = .first)) = true ∧
    0 < ((d.days d.file.horizon.cut.day).debts .second).principal)

theorem early_exact : earlyTest d = true ↔ BookCash.isolated G C d.days d.refusal := by
  simp only [earlyTest,decide_eq_true_iff]
  rfl

end Desk

end Obligations.Audit.BookFill.Intake
