import Audit.BookClaimReleaseModel
namespace Obligations.Audit.BookClaimReleaseGuard
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)

def proposal (rightsKnown : Option Bool) : Release String :=
  match rightsKnown with
  | some intact => offer false intact
  | none => {offer false true with thirdPartyRightsIntact := .pending}

theorem needsRights (b : Ledger) :
    evaluate (proposal none) b (day 20) (day 20) = .error (.factNeeded "conditional") := rfl

theorem unknown (b : Ledger) (fresh : b.releases = []) (free : b.pacts = []) :
    (proposal none).apply b (day 20) (day 20) = .error (.factNeeded "conditional") := by
  let a := proposal none
  rcases b with ⟨duties,records,proofs,pacts,docs⟩
  change docs = [] at fresh
  change pacts = [] at free
  subst docs pacts
  let b : Ledger := ⟨duties,records,proofs,[],[]⟩
  have date : orderDate (.single a) b (day 20) (day 20) = .error (.factNeeded "conditional") := rfl
  have one : [Document.single a].eraseDups = [Document.single a] := rfl
  unfold Release.apply
  unfoldRelease Document.apply
  simp only [one,List.map_nil,List.filter_nil,List.any_nil,List.mapM_cons,List.mapM_nil,
    bind,Except.bind,pure,Except.pure]
  unfold orderDate at date
  erw [date]
  rfl

theorem requiresIntact (v : View) (o : Result) (p : possible v o)
    (e : Option Bool) (r : Forgiveness.Result String)
    (done : (proposal e).apply o.2.book (day 20) (day 20) = .ok r)
    (changed : r.book.pacts ≠ o.2.book.pacts ∨ r.effective ≠ none ∨ r.status = .confirmed) :
    e = some true := by
  obtain ⟨_,fresh,free⟩ := BookClaimRelease.allBooks v o p
  rcases e with (_|(_|_))
  · rw [unknown _ fresh free] at done
    contradiction
  · have stop := stopped v o p false false (.inr rfl)
    have eq := Except.ok.inj (done.symm.trans stop)
    subst r
    rcases changed with h|h|h
    · exact False.elim (h rfl)
    · exact False.elim (h rfl)
    · exact Status.noConfusion (show Status.ineffective = .confirmed from h)
  · rfl

open Discharge
open BookClaimHistory (Row)
open Surety (Moment)
variable (b : Ledger) (docs : List (Document String String))

theorem sameRows (d : Duty String String) (key : Target String String) (date : Moment)
    (rs selected todo : List Row) (s : HistoryFrom d.case date)
    (all : ∀ x ∈ selected, x ∈ todo ∨ x.confirmedIn d key date s.val) :
    d.readRows {b with releases := docs} key date rs selected todo s all =
      d.readRows b key date rs selected todo s all := by
  induction todo generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Duty.readRows,Duty.readRows]
    simp only [ih]
    rfl

theorem sameRemaining (free : b.pacts = []) (key : Target String String) (cut date : Moment)
    (extent : Extent) :
    ({b with releases := docs} : Ledger).remaining key cut date extent =
      b.remaining key cut date extent := by
  rcases b with ⟨ds,rs,ps,agreements,old⟩
  change agreements = [] at free
  subst agreements
  let b : Ledger := ⟨ds,rs,ps,[],old⟩
  have read : ∀ d : Duty String String, d.readRecordedHistory {b with releases := docs} key cut date =
      d.readRecordedHistory b key cut date := by
    intro d
    simp only [Duty.readRecordedHistory,sameRows b docs]
    rfl
  change ({b with releases := docs} : Ledger).remaining key cut date extent = b.remaining key cut date extent
  simp only [Discharge.Book.remaining,Discharge.Book.history,Duty.readHistory,read]
  rfl

theorem preserveBuyer (v : View) (o : Result) (p : possible v o)
    (e : Option Bool) (no : e ≠ some true) (r : Forgiveness.Result String)
    (done : (proposal e).apply o.2.book (day 20) (day 20) = .ok r) :
    r.book.remaining main (day 20) (day 20) (.part ⟨0,30*o.1.k⟩) =
      .ok (o.1.last.acquired-o.2.applied "n") := by
  obtain ⟨book,fresh,free,slice⟩ := BookClaimRelease.history v o p
  rcases e with (_|(_|_))
  · rw [unknown _ fresh free] at done
    contradiction
  · have stop := stopped v o p false false (.inr rfl)
    have eq := Except.ok.inj (done.symm.trans stop)
    subst r
    rw [slice,(BookClaimSetoffCase.balances o.1).2.2.1,Nat.mul_comm o.1.k 30]
    exact (sameRemaining _ _ free _ _ _ _).trans book.2.2.2.1
  · contradiction

end Obligations.Audit.BookClaimReleaseGuard
