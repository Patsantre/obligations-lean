import Audit.BookCaseKeyCompare
namespace Obligations.Audit.BookCaseKey
open BookFill BookFill.Intake BookReadings AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {P B T : Type} [DecidableEq P] [DecidableEq B] [DecidableEq T]
open Consistency Composition BookSetoffIntake
open BookPositive BookSemantic BookUnified BookLedger Versions Versions.Catalog
variable {I K : Type}
open IndependentGuarantee.BeneficiaryLiability (Shares)
open BookSync (mainRow readSheet legal hearingOf lossOf effects)

def receipt (p : Packet String B) : Ref :=
  let q := BookRevaluation.docket p.till.file p.till.days
  let l := p.bank.ledger
  ⟨((BookSanctions.hearing q).ref,(BookSanctions.hearing q).assessment.cut,
     (BookSanctions.hearing q).assessment.knownThrough),
   (l.contract.bank,l.contract.id,l.contract.request,p.price.contract,p.price.buyer,
     p.price.seller,BookBank.finalDay l)⟩

theorem from_receipt (p : Packet String B) (z : Desk.Form String B) (ok : validForm p z) :
    receipt p = fromForm z := by
  rw [← trace _ _ ok]
  have link := ((usable_exact _).mp ok.2.2).2.1.2.2.2.2.2.1
  unfold receipt
  dsimp only
  have till : TillLink p.till p.q := ok.1.2.2
  rw [till.hearing,link.1,link.2.1,link.2.2.1]
  rfl

def accounting (p : Packet String B) (x : Option Nat) :=
  ∃ y, Block.solved p.terms sarbash (tillBlock p.till) (tillSource p.till) y ∧
    tillLaw p.till y x ∧ ∀ z, Block.solved p.terms sarbash (tillBlock p.till)
      (tillSource p.till) z → z = y

theorem till_proof (p : Packet String B) (z : Desk.Form String B) (ok : validForm p z)
    (x : Option Nat) :
    accounting p x ↔ BookSanctions.allowed p.q x := by
  have link : TillLink p.till p.q := ok.1.2.2
  have legal := till_valid p.till p.terms _ link.checked
  unfold accounting
  rw [← ok.2.1]
  constructor
  · rintro ⟨y,h,law,_⟩
    exact (till_exact _ _ _ _ link h _).mp law
  intro allowed
  obtain ⟨y,h⟩ := Block.exists_solution _ _ _ _ legal
  exact ⟨y,h,(till_exact _ _ _ _ link h _).mpr allowed,
    fun _ u => Block.unique _ _ _ _ legal _ _ u h⟩

end Obligations.Audit.BookCaseKey
