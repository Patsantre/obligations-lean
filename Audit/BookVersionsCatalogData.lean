import Audit.BookVersionsCatalogCheck
namespace Obligations.Audit.BookFill.Versions.Tests
open Consistency Composition BookReadings BookChronology Identity Documents
open ChargeTests BookSanctionTests Origin
set_option maxHeartbeats 180000
set_option maxRecDepth 8192


open Catalog
variable (n : Pending) (first last : Observed)

open BookCashBankTests (L over rates award2 check2)
theorem change_choice (m : Pending) : Preserved (records n first last false)
    (records m first last false) := by
  refine ⟨Eq.refl (ctx pending),?_,Eq.refl (⟨L over,"кандидат",rates,award2,check2,50,none,by decide,by intro _ h; contradiction⟩ : BankSource String),Eq.refl (some first.val),Eq.refl limited,
    Eq.refl (receive cappedOut 5 partialSale),Eq.refl 100,Eq.refl endDate,Eq.refl 8,
    Eq.refl 500,Eq.refl (⟨none,.prohibited⟩ : Terms)⟩
  exact (matching m first last).trans (matching n first last).symm


theorem can_move : adjustable (records n first last false) := by
  intro x ok
  change BookSanctions.allowed (ctx pending) x at ok
  have h := (BookSanctions.unfiled _ BookSanctionTests.before rfl _).mp ok
  cases x with
  | none => contradiction
  | some v => exact ⟨_,change_choice n first last ⟨v,h⟩,rfl⟩

theorem anchored_records (i : Bool) : anchored (records n first last i) := by
  unfold anchored courtFacts
  cases i <;> dsimp only [records,scenarios,branch,Events.prepare,Origin.build] <;>
    rw [Documents.court_input]
  · rfl
  · exact ⟨minor.valid,minor.afterInterest,minor.booked,minor.ended,minor.start,minor.atReceipt,minor.split,minor.dueNow⟩
  · rfl
  · exact laterSale

theorem ready_records (locked : Bool) :
    Catalog.ready (records n first last) (fun _ => locked = true) := by
  refine ⟨anchored_records n first last,?_⟩
  intro i free
  cases i
  · exact can_move n first last
  exact (free (.inr (by intro bad; cases bad))).elim

end Obligations.Audit.BookFill.Versions.Tests
