import Audit.BookClaimReplayAgain
namespace Obligations.Audit.BookClaimReplayQueue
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
open BookClaimReplayOne
abbrev Dated := Moment × Doc
abbrev State := MProd Ledger (MProd (Option Moment) Status)
def step (doc : Doc) (cut known : Moment) (item : Dated) (s : State) :
    Calc (ForInStep State) := do
  let r ← single item.2 s.1 cut known
  if item.2.id == doc.id then
    pure PUnit.unit
    pure (.yield ⟨r.book,r.effective,r.status⟩)
  else
    pure PUnit.unit
    pure (.yield ⟨r.book,s.2.1,s.2.2⟩)

def sort (xs : List Dated) := xs.foldr (Delay.orderedInsert (fun x y => x.1.before y.1)) []

def dates (docs : List Doc) (b : Ledger) (cut known : Moment) : Calc (List Dated) :=
  docs.mapM fun d => do return (← orderDate d b cut known,d)

def run (doc : Doc) (docs : List Doc) (b : Ledger) (cut known : Moment) : Calc Receipt := do
  let dated ← dates docs b cut known
  let s ← forIn (sort dated) (⟨b,none,Status.noRelease⟩ : State) (step doc cut known)
  return ⟨s.2.2,s.2.1,{s.1 with releases := docs}⟩

def base (b : Ledger) := {reset b with releases := []}
def docs (doc : Doc) (b : Ledger) := (doc :: b.releases).eraseDups

theorem algorithm (a : Release String) (b : Ledger) (cut known : Moment)
    (o : Receipt) (done : a.apply b cut known = .ok o) :
    run (.single a) (docs (.single a) b) (base b) cut known = .ok o := by
  unfold Release.apply at done
  revert done
  unfoldRelease Document.apply
  intro done
  dsimp only at done
  split at done
  · contradiction
  obtain ⟨_,_,done⟩ := peel done
  split at done
  · contradiction
  obtain ⟨_,_,done⟩ := peel done
  split at done
  · contradiction
  obtain ⟨_,_,done⟩ := peel done
  exact done

end Obligations.Audit.BookClaimReplayQueue
