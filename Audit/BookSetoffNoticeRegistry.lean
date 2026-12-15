import Audit.BookSetoffNoticeTests
import Audit.BookLedgerLaw
namespace Obligations.Audit.BookSetoffNotice
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open BookFill BookFill.ChargeTests BookReadings BookLedger
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
local notation "F" => finish part objected intact yes seq

def aligned (f : Finale String) :=
  f.assignment.notice = f.notice ∧ f.book = BookCashOffsetTests.expired.other ∧
  f.notice = BookCashOffsetTests.expired.notice ∧
  BookCashOffsetTests.post BookCashOffsetTests.expired .sarbash2016 = .ok (some f.assignment)

theorem source : aligned F ∧
    BookCashOffsetTests.primary.notice ≠ (F).notice ∧
    BookCashOffsetTests.primary.applied = (F).assignment.applied := by
  refine ⟨⟨rfl,rfl,rfl,rfl⟩,?_,rfl⟩
  intro e
  have h := congrArg (fun n : Setoff.Notice String =>
    n.active.limitationExpired.atTime BookCashRaceTests.t) e
  change some false = some true at h
  contradiction

theorem linked_rows {P I : Type} [DecidableEq P] [DecidableEq I]
    (f : Finale P) (t : Terms) (r : Profile) (x : FinalAnswers P)
    (c : ClaimTransfer.Denominated P I) (basis : Basis P) (reading : Reading)
    (awareness) (earlyScope)
    (delivered : f.notice.delivered = some f.date)
    (expired : f.notice.active.limitationExpired.atTime f.date = some true)
    (run : assessOn c f.book basis f.notice reading awareness earlyScope = .ok (some f.assignment))
    (sol : finalSolved f t r x) :
    f.assignment.notice = f.notice ∧ f.assignment.ledger.entries = [] ∧
    (x .posting).applied f.notice.id = 0 ∧ x .bar = [] ∧
    x .assigned = ((0,f.assignment.holderBefore) : Nat × Nat) := by
  obtain ⟨⟨_,_,_,_,same,_⟩,law⟩ := assessed_details _ _ _ _ _ _ _ _ run
  have empty := (law f.date delivered).1 expired
  have no := Setoff.barredNotice f.book f.notice f.date
    (Setoff.activeLimitationBars _ _ expired)
  cases e : Setoff.evaluate f.book [f.notice] f.date with
  | error err => rw [e] at no; contradiction
  | ok z =>
    rw [e] at no
    have posted : 2 * z.applied f.notice.id = 2 * (x .posting).applied f.notice.id :=
      (sol .posting).2 .entries f.notice.id _ ⟨.head _,z,e,rfl⟩
    have zero : z.applied f.notice.id = 0 := by
      simp [Setoff.Result.applied,Except.ok.inj no]
    have used : (x .assigned).1 = f.assignment.applied := (sol .assigned).1.1
    have sum : (x .assigned).1 + (x .assigned).2 = f.assignment.holderBefore :=
      (sol .assigned).1.2.1
    have nil : f.assignment.applied = 0 := by
      simp [AssignedSetoff.Result.applied,Setoff.Result.applied,empty]
    exact ⟨same,empty,by omega,(sol .bar).1,Prod.ext (used.trans nil) (by dsimp; omega)⟩

open BookCashTests (d cash a)
open BookCashRaceTests (reg)
open BookCashOffsetTests (expired)

theorem common105 (mode : BookCoercion.Reading) (delta : Int)
    (xs : BookChronology.Lawsuits String String) (o)
    (acceptedRows : accepted mode part objected intact yes seq delta xs o) :
    aligned F ∧ (endAt part objected intact yes seq o .posting : Nat) = (0 : Nat) ∧
    endAt part objected intact yes seq o .bar = ([] : List Setoff.Match) ∧
    endAt part objected intact yes seq o .assigned = ((0,700) : Nat × Nat) := by
  obtain ⟨_,_,_,_,z,sol,_,_,visible⟩ :=
    every mode part objected intact yes seq delta xs o acceptedRows
  have rows := linked_rows F _ sarbash z (BookCash.denominated d cash a (reg 300))
    expired.basis .sarbash2016 (reg 300).evidence.awareness expired.early
    rfl rfl (source part objected intact yes seq).1.2.2.2 sol
  rw [visible]
  exact ⟨(source part objected intact yes seq).1,rows.2.2.1,rows.2.2.2.1,rows.2.2.2.2⟩
end Obligations.Audit.BookSetoffNotice
