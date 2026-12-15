import Audit.BookForfeitLaw
namespace Obligations.Audit.BookForfeit
open Penalty CurrencyClause
variable {K P : Type}

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => priceBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)

structure Claim where
  agreement : Agreement String
  event : Nat
  law : Option Statutory
  origin : Origin
  file : File

def chosen (s : Claim) (id : String) : Prop :=
  select id .contract s.law (some (clause s.agreement id s.event)) =
    .ok (some ⟨s.origin,s.file.tariff⟩)

def justified (s : Claim) : Prop :=
  chosen s (y .backing).1.principal.id ∧ realizable y s.file

def matchesClaim (s : Claim) : Prop :=
  (match select BookAccessory.base.id .contract s.law
      (some (clause s.agreement BookAccessory.base.id s.event)) with
    | .ok (some t) => decide (t = ⟨s.origin,s.file.tariff⟩)
    | _ => false) = true ∧ checkFile s.file = true

theorem claim_iff (h : Block.solved T BookReadings.sarbash J (priceSource invoice true 50) y)
    (s : Claim) : justified y s ↔ matchesClaim s := by
  have i := (price_balance (L over) invoice true 50 T BookReadings.sarbash invoice_link y h).1
  change _ = BookAccessory.base.id at i
  unfold justified matchesClaim chosen
  rw [file_iff y h, i]
  cases select BookAccessory.base.id .contract s.law
      (some (clause s.agreement BookAccessory.base.id s.event)) with
  | error _ => simp
  | ok t => cases t <;> simp

end Obligations.Audit.BookForfeit
