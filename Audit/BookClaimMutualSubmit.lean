import Audit.BookClaimMutualLoop
namespace Obligations.Audit.BookClaimMutualSubmit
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

abbrev submit := releaseImpl% Document.apply

theorem singleEq (a : Release String) (b : Ledger) (cut known : Moment) :
    submit (.single a) b cut known = a.apply b cut known := rfl

theorem mutualEq (id : String) (a z : Release String) (b : Ledger) (cut known : Moment) :
    submit (.mutual id a z) b cut known = Forgiveness.mutualRelease id a z b cut known := rfl

theorem algorithmDoc (a : Doc) (b : Ledger) (cut known : Moment)
    (o : Receipt) (done : submit a b cut known = .ok o) :
    run a (docs a b) (base b) cut known = .ok o := by
  unfold submit at done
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

theorem cleanDoc (b : Ledger) (a : Doc) (cut known : Moment) :
    submit a b cut known = submit a (reset b) cut known := by
  have twice : (b.pacts.filter (keep b.releases)).filter (keep b.releases) =
      b.pacts.filter (keep b.releases) := by
    generalize b.pacts = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases e : keep b.releases x <;> simp [List.filter,e,ih]
  unfold submit
  unfoldRelease Document.apply
  unfold reset keep at *
  dsimp only
  rw [twice]



def cap (cut : Moment) (d : Discharge.Duty String String) :=
  let s := d.case.schedule
  {d with case := {d.case with schedule := {s with completeThrough := if cut.before s.completeThrough then cut else s.completeThrough}}}

theorem twice (cut : Moment) (b : Ledger) :
    (b.throughDate cut).throughDate cut = b.throughDate cut := by
  have once (d : Discharge.Duty String String) : cap cut (cap cut d) = cap cut d := by
    simp only [cap]
    split <;> simp_all
  have merge (xs : List (Discharge.Duty String String)) :
      (xs.map (cap cut)).map (cap cut) = xs.map (cap cut) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,once,ih]
  exact congrArg (fun ds => {b with duties := ds}) (merge b.duties)

end Obligations.Audit.BookClaimMutualSubmit
