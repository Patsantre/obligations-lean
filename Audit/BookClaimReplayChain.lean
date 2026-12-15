import Audit.BookClaimReplayArchive
namespace Obligations.Audit.BookClaimReplayChain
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

/-- Документы перечисляются от последнего принятого к первому.
Дата осведомлённости у каждого расчёта своя. -/
inductive Trail (start : Ledger) (cut : Moment) : List Doc → Ledger → Prop where
  | empty : Trail start cut [] start
  | more {ds : List Doc} {b : Ledger} (before : Trail start cut ds b)
      (a : Release String) (known : Moment) (out : Receipt)
      (posted : a.apply b cut known = .ok out) :
      Trail start cut (Document.single a :: ds).eraseDups out.book

theorem source (start : Ledger) (cut : Moment) (ds : List Doc) (b : Ledger)
    (init : initial start cut) (path : Trail start cut ds b) :
    individual ds ∧ b.releases = ds ∧ base b = start := by
  induction path with
  | empty =>
    refine ⟨(by intro d h; cases h),init.2.1,?_⟩
    unfold base reset
    rw [retain _ _ init.1]
    exact congrArg (fun rs => {start with releases := rs}) init.2.1.symm
  | @more ds prev _path a known out posted ih =>
    obtain ⟨one,list,clean⟩ := ih
    have only := uniqueDocs _ (add a ds one)
    have h := algorithm a prev cut known out posted
    unfold docs at h
    rw [list,clean] at h
    exact ⟨only,recover _ _ _ _ _ _ init only h⟩

theorem direct (start : Ledger) (cut : Moment) (ds : List Doc) (b : Ledger)
    (init : initial start cut) (path : Trail start cut ds b)
    (a : Release String) (known : Moment) :
    a.apply b cut known = a.apply {start with releases := ds} cut known := by
  obtain ⟨_,list,eq⟩ := source start cut ds b init path
  have recoverBook : reset b = {start with releases := ds} := by
    rw [← eq,← list]
    rfl
  rw [clean b,recoverBook]

theorem together (v : View) (o : Result) (p : possible v o) (ds : List Doc) (b : Ledger)
    (path : Trail o.2.book (day 20) ds b) :
    b.records = o.2.book.records ∧ b.proofs = o.2.book.proofs ∧ b.duties = o.2.book.duties ∧
    b.releases = ds ∧
    ∀ a : Release String, ∀ known : Moment,
      a.apply b (day 20) known = a.apply {o.2.book with releases := ds} (day 20) known := by
  obtain ⟨_,fresh,free,slice⟩ := BookClaimRelease.history v o p
  have init : initial o.2.book (day 20) := noPacts _ _ ⟨free,fresh,slice⟩
  obtain ⟨_,list,eq⟩ := source _ _ _ _ init path
  have r := congrArg Discharge.Book.records eq
  have e := congrArg Discharge.Book.proofs eq
  have d := congrArg Discharge.Book.duties eq
  exact ⟨r,e,d,list,direct _ _ ds b init path⟩

end Obligations.Audit.BookClaimReplayChain
