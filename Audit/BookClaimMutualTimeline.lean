import Audit.BookClaimMutualSubmit
namespace Obligations.Audit.BookClaimMutualTimeline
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

def original (start : Ledger) :=
  (∀ p ∈ start.pacts, p.fromRelease = false) ∧ start.releases = []

/-- Срез восстанавливается по исходным обязанностям. Записи и доказательства
берутся из предыдущего результата. -/
def refresh (start b : Ledger) (cut : Moment) : Ledger :=
  {b with duties := (start.throughDate cut).duties}

inductive Timeline (start : Ledger) : Moment → List Doc → Ledger → Prop where
  | beginAt (cut : Moment) : Timeline start cut [] (start.throughDate cut)
  | more {old : Moment} {ds : List Doc} {b : Ledger} (previous : Timeline start old ds b)
      (d : Doc) (cut known : Moment) (out : Receipt)
      (done : submit d (refresh start b cut) cut known = .ok out) :
      Timeline start cut (d :: ds).eraseDups out.book

theorem atCut (start : Ledger) (init : original start) (cut : Moment) :
    initial (start.throughDate cut) cut := ⟨init.1,init.2,twice cut start⟩

theorem summary (start : Ledger) (old : Moment) (ds : List Doc) (b : Ledger)
    (init : original start) (path : Timeline start old ds b) :
    b.releases = ds ∧ base b = start.throughDate old := by
  induction path with
  | beginAt cut =>
    refine ⟨init.2,?_⟩
    have h := atCut start init cut
    unfold base reset
    rw [retain _ _ h.1]
    exact congrArg (fun rs => {start.throughDate cut with releases := rs}) h.2.1.symm
  | @more old ds b _ d cut known o done ih =>
    have restored : base (refresh start b cut) = start.throughDate cut := by
      have e := congrArg (fun x => refresh start x cut) ih.2
      exact e
    have h := algorithmDoc d _ _ _ _ done
    have list : (refresh start b cut).releases = ds := ih.1
    unfold docs at h
    rw [list,restored] at h
    exact recover _ _ _ _ _ _ (atCut start init cut) h

theorem direct (start : Ledger) (old : Moment) (ds : List Doc) (b : Ledger)
    (init : original start) (path : Timeline start old ds b)
    (d : Doc) (cut known : Moment) :
    submit d (refresh start b cut) cut known =
      submit d {start.throughDate cut with releases := ds} cut known := by
  obtain ⟨list,src⟩ := summary _ _ _ _ init path
  have eq : reset (refresh start b cut) = {start.throughDate cut with releases := ds} := by
    have e := congrArg (fun x => refresh start x cut) src
    change base (refresh start b cut) = start.throughDate cut at e
    rw [← e,← list]
    rfl
  rw [cleanDoc (refresh start b cut),eq]

theorem fixed (start : Ledger) (old : Moment) (ds : List Doc) (b : Ledger)
    (init : original start) (path : Timeline start old ds b)
    (d : Doc) (known : Moment) :
    submit d b old known = submit d {start.throughDate old with releases := ds} old known := by
  have h := direct _ _ _ _ init path d old known
  have e := congrArg Discharge.Book.duties (summary _ _ _ _ init path).2
  unfold refresh at h
  rw [← e] at h
  exact h

end Obligations.Audit.BookClaimMutualTimeline
