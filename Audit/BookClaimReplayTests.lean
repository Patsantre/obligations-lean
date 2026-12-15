import Audit.BookClaimReplayNotice
namespace Obligations.Audit.BookClaimReplayTests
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
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue
open BookClaimReplayDates
open BookClaimReplayLoop
open BookClaimReplayArchive
open BookClaimReplayChain
open BookClaimReplayNotice

def revised (b : Ledger) (intact : Bool) :=
  let a := notice true intact
  ∀ early : Receipt, a.apply b (day 20) (day 20) = .ok early →
    a.apply early.book (day 20) (day 22) = .error (.factNeeded "release-by-notice") ∧
    a.apply early.book (day 20) (day 23) =
      .ok ⟨.objected,none,{b with releases := [.single a]}⟩ ∧
    ∀ key cut known extent,
      ({b with releases := [.single a]} : Ledger).remaining key cut known extent =
        b.remaining key cut known extent

theorem objection (b : Ledger) (init : ready b (day 20)) (intact : Bool) :
    revised b intact := by
  intro early run
  rw [BookClaimReplayAgain.again _ _ _ _ _ _ init.2.1 init.1 run,
    BookClaimReplayAgain.again _ _ _ _ _ _ init.2.1 init.1 run,init.2.2]
  exact ⟨pending _ _ init,objected _ _ init,BookClaimReleaseGuard.sameRemaining _ _ init.1⟩

def consistent (v : View) (o : Result) :=
  possible v o ∧
  (∀ r c f, BookClaimReleaseModel.asserts v r c f → BookClaimReleaseModel.meets o c f) ∧
  (∀ ds b, Trail o.2.book (day 20) ds b →
    b.records = o.2.book.records ∧ b.proofs = o.2.book.proofs ∧ b.duties = o.2.book.duties ∧
    b.releases = ds ∧
    ∀ a : Release String, ∀ known : Moment,
      a.apply b (day 20) known = a.apply {o.2.book with releases := ds} (day 20) known) ∧
  (∀ intact, revised o.2.book intact) ∧
  (∀ obj intact, ∃ x : ForgivenessConsentConsistency.Outcome,
      (∀ route : ForgivenessConsentConsistency.Route, ForgivenessConsentConsistency.model.derives
        (localView obj intact) route () (.ok x)) ∧
      evaluate (notice obj intact) o.2.book (day 20) (day 23) =
        .ok (x.1, x.2.1.map (fun _ => day 19)))

theorem extended (v : View) (o : Result) (p : possible v o) : consistent v o := by
  obtain ⟨_,fresh,free,slice⟩ := BookClaimRelease.history v o p
  exact ⟨p,BookClaimReleaseModel.every _ _ p,together v o p,
    objection _ ⟨free,fresh,slice⟩,aligned _⟩

theorem unique (v : View) (x y : Result) (p : consistent v x) (q : consistent v y) : x = y :=
  BookClaimPolicyModel.unique _ _ _ p.1 q.1

theorem witness105 (i : Input) (a : Reading) :
    (∃ o, consistent ⟨i,day 20,day 20,a⟩ o) ↔
    0 < i.k ∧ i.z ≤ i.k*29 ∧ BookClaimPolicyModel.ready i a := by
  rw [← BookClaimPolicyModel.domain]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1⟩,fun ⟨o,p⟩ => ⟨o,extended _ o p⟩⟩

def sample := (file 1 29 .basis none none).book

def balance (b : Ledger) (known : Moment) :=
  b.remaining main (day 20) known

def check : Calc (Status × Nat × Status × Nat) := do
  let a := notice true true
  let first ← a.apply sample (day 20) (day 20)
  let last ← a.apply first.book (day 20) (day 23)
  return (first.status,← balance first.book (day 20),last.status,← balance last.book (day 23))

theorem restore : check = .ok (.presumed,0,.objected,1) := by rfl

end Obligations.Audit.BookClaimReplayTests
