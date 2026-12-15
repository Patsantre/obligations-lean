import Audit.BookIntakeReviewAll
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Examples
open BookCashBankTests (L over rates award2)
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def original : BankFile String :=
  ⟨L over,"кандидат",rates,award2,50,none⟩

def invalidLoss := {original with loss := 451}
def invalidSplit := {original with established := some ⟨0,0,50⟩}
def invalidActor := {original with candidate := original.ledger.principal}
def invalidAward := {original with award := {award2 with grossLiability := award2.grossLiability+1}}

theorem accepted : original.check = true := by decide
theorem excessive : invalidLoss.check = false := by decide
theorem allocation : invalidSplit.check = false := by decide
theorem actor : invalidActor.check = false := by decide
theorem inflated : invalidAward.check = false := by decide

theorem rawInfinite105 : unified (strip ∘ series) (locked false) sarbash :=
  (strip_iff _ _ _).mpr infinite105

theorem rawLocked : ¬unified (strip ∘ series) (locked true) sarbash :=
  fun ok => freeze_fails ((strip_iff _ _ _).mp ok)

def corrupt (i : Nat × Bool) :=
  if i = (15,false) then (strip (series i)).replaceBank invalidSplit else strip (series i)

theorem one_alteration : ¬unified corrupt (locked false) sarbash :=
  no_bank _ _ _ (15,false) allocation

end Examples
end Obligations.Audit.BookFill.Intake
