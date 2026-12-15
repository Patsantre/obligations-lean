import Audit.BookClaimSelectionNotice
namespace Obligations.Audit.BookClaimSelectionReplay
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint
open BookClaimConcurrentPost
open Setoff (Chunk Match)
open BookClaimSelection
open BookClaimSelectionOpen
open Setoff (portionUnits availableAmount postChunks packJournal packAvailable Stage Working)
open BookClaimSelectionPack
open BookClaimSelectionStage
open BookClaimSelectionWrite
open Setoff (Notice)
open BookClaimSelectionNotice

def issued : Setoff.Result String :=
  ⟨day 20,combined k z w s (some false) (some false),[entry z w]⟩

theorem clean (ids : List String) : Setoff.sourceBook (l k z s) ids = l k z s := by
  let set := fun xs => {(l k z s) with records := xs}
  exact congrArg set (retained k z ids)

theorem collect (pos : 0 < k) (nw : 0 < w) :
    Setoff.collectStages (l k z s) [request k z w s] (fun _ => buyer) (day 20) =
      .ok [stage k (request k z w s) (some true)] := by
  let n := request k z w s
  have one : [n].eraseDups = [n] := rfl
  change Setoff.collectStages _ [n] _ _ = _
  simp only [Setoff.collectStages,one,clean,List.forIn_cons,List.forIn_nil,stages k z w s pos nw,
    bind,Except.bind,pure,Except.pure]
  rfl

def initial (b : Ledger) : Working b (day 20) := ⟨⟨day 20,b,[]⟩,.initial,rfl,rfl⟩
def replay (b : Ledger) (xs : Scan) (out : Setoff.Result String) :=
  ∃ last : Working b (day 20), Setoff.PostedInSequence (day 20) xs (initial b) last ∧
    {last.toResult with entries := last.entries.reverse} = out

theorem assign (pos : 0 < k) (le : z ≤ 29*k) (nw : 0 < w) (bound : w ≤ k) :
    Setoff.postAssigned (l k z s) (request k z w s) buyer (day 20) = .ok (issued k z w s) := by
  apply (Setoff.postAssigned_iff_steps ..).mpr
  refine ⟨_,collect k z w s pos nw,?_⟩
  let n := request k z w s
  change replay ((Setoff.sourceBook (l k z s) [n.id]).throughDate (day 20))
    [stage k n (some true)] (issued k z w s)
  rw [clean,show (l k z s).throughDate (day 20) = l k z s from rfl]
  let final := BookClaimSelectionStage.finish k z w s (some false) (some false)
  refine ⟨final,?_,rfl⟩
  rw [Setoff.PostedInSequence]
  refine ⟨final,postOne k z w s (some false) (some false) pos le nw bound n rfl rfl rfl rfl,
    ?_,?_⟩
  · intro t h; cases h
  · rw [Setoff.PostedInSequence]

end Obligations.Audit.BookClaimSelectionReplay
