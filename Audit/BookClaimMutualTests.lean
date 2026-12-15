import Audit.BookClaimMutualReview
namespace Obligations.Audit.BookClaimMutualTests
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
open BookClaimReplayLoop (valid strip)
open BookClaimReplayArchive (initial retain noPacts)
open BookClaimMutual
open BookClaimMutualPair
open BookClaimMutualLoop
open BookClaimMutualSubmit
open BookClaimMutualTimeline
open BookClaimMutualOrder
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio (Reorder)
open BookClaimMutualTie
open BookClaimMutualReview

theorem replay (start : Ledger) (init : original start) (cut known : Moment)
    (xs : List Doc) (b last : Ledger)
    (path : ∃ ds, Timeline start cut ds b)
    (success : sequence cut known b xs = .ok last) :
    ∃ ds, Timeline start cut ds last := by
  induction xs generalizing b with
  | nil =>
    have e : b = last := Except.ok.inj success
    exact e ▸ path
  | cons d xs ih =>
    obtain ⟨ds,h⟩ := path
    rw [sequence] at success
    obtain ⟨r,done,tail⟩ := peel success
    have restored : refresh start b cut = b := by
      have e := congrArg Discharge.Book.duties (summary _ _ _ _ init h).2
      unfold refresh
      rw [← e]
      rfl
    exact ih r.book ⟨_,.more h d cut known r (by rw [restored]; exact done)⟩ tail

def reads (last : Ledger) (cut known : Moment) (qs : List Query) : Calc (List Nat) :=
  qs.mapM fun q => last.remaining q.1 cut known q.2

theorem accepted (start : Ledger) (init : original start) (cut known : Moment)
    (qs : List Query) (ds : List Doc) (ns : List Nat)
    (ok : check (start.throughDate cut) cut known qs ds = some (.balances ns))
    (xs : List Doc) (order : Reorder ds xs) :
    ∃ last archive, sequence cut known (start.throughDate cut) xs = .ok last ∧
      Timeline start cut archive last ∧ reads last cut known qs = .ok ns ∧
      last.records = start.records ∧ last.proofs = start.proofs ∧
      ∀ d t u, submit d (refresh start last t) t u =
        submit d {start.throughDate t with releases := archive} t u := by
  have eq := (complete ..).mp ok xs order
  unfold report at eq
  dsimp only at eq
  split at eq
  · rename_i ys result
    cases eq
    obtain ⟨last,success,read⟩ := peel result
    obtain ⟨archive,path⟩ := replay start init cut known xs _ last ⟨_,.beginAt cut⟩ success
    have src := (summary _ _ _ _ init path).2
    have a := congrArg Discharge.Book.records src
    have b := congrArg Discharge.Book.proofs src
    exact ⟨last,archive,success,path,read,a,b,direct _ _ _ _ init path⟩
  · contradiction

theorem disagreement (b : Ledger) (cut known : Moment) (qs : List Query) (ds : List Doc) :
    check b cut known qs ds = none ↔
      ∃ ys, Reorder ds ys ∧ report b cut known qs ds ≠ report b cut known qs ys := by
  constructor
  · intro missing
    apply Classical.byContradiction
    intro no
    have same : check b cut known qs ds = some (report b cut known qs ds) := by
      apply (complete ..).mpr
      intro ys order
      exact Classical.byContradiction (fun neq => no ⟨ys,order,Ne.symm neq⟩)
    rw [missing] at same
    contradiction
  · rintro ⟨ys,order,neq⟩
    exact splitDecision _ order neq

def consistent (v : View) (o : Result) :=
  BookClaimReplayTests.consistent v o ∧
    (∀ old ds b, Timeline o.2.book old ds b → ∀ d cut known,
      submit d (refresh o.2.book b cut) cut known =
        submit d {o.2.book.throughDate cut with releases := ds} cut known) ∧
    (∀ cut known qs ds ns, check (o.2.book.throughDate cut) cut known qs ds = some (.balances ns) →
      ∀ xs, Reorder ds xs →
      ∃ last archive, sequence cut known (o.2.book.throughDate cut) xs = .ok last ∧
        Timeline o.2.book cut archive last ∧ reads last cut known qs = .ok ns ∧
        last.records = o.2.book.records ∧ last.proofs = o.2.book.proofs)

theorem extend (v : View) (o : Result) (p : possible v o) : consistent v o := by
  obtain ⟨_,fresh,free,_⟩ := BookClaimRelease.history v o p
  have init : original o.2.book := by
    refine ⟨?_,fresh⟩
    rw [free]
    intro q h; cases h
  refine ⟨BookClaimReplayTests.extended v o p,fun _ _ _ path => direct _ _ _ _ init path,?_⟩
  intro cut known qs ds ns ok xs order
  obtain ⟨l,ar,s,t,r,a,b,_⟩ := accepted o.2.book init cut known qs ds ns ok xs order
  exact ⟨l,ar,s,t,r,a,b⟩

theorem witness105 (i : Input) (a : Reading) :
    (∃ o, consistent ⟨i,day 20,day 20,a⟩ o) ↔
    0 < i.k ∧ i.z ≤ i.k*29 ∧ BookClaimPolicyModel.ready i a := by
  rw [← BookClaimPolicyModel.domain]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1.1⟩,fun ⟨o,p⟩ => ⟨o,extend _ o p⟩⟩

theorem unique (v : View) (x y : Result) (p : consistent v x) (q : consistent v y) : x = y :=
  BookClaimReplayTests.unique _ _ _ p.1 q.1

end Obligations.Audit.BookClaimMutualTests
