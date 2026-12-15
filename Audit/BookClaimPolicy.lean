import Audit.BookClaimSelectionTests
namespace Obligations.Audit.BookClaimPolicy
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
open BookClaimSelectionReplay
open BookClaimSetoffJoint (enabled)
open BookClaimSelectionPost
open BookClaimBookCheck
open BookClaimSelectionDay

def req : Notice String :=
  {request k z w s with prohibitions := (BookProhibit.notice 12 law pact).prohibitions}
theorem cal :
    (req k z w s law pact).activeCalendar (counter k s) = .ok [⟨day 12,k⟩] :=
  activeCalendar k z w s

theorem emptyStages (nw : 0 < w) (h : BookProhibit.clear law pact = some false) :
    (req k z w s law pact).stages (l k z s) (day 20) buyer = .ok [] := by
  let n := req k z w s law pact
  have del : n.delivered = some (day 20) := rfl
  have cap : (n.limit == some 0) = false := by
    change (some w == some 0) = false
    simp [Nat.ne_of_gt nw]
  change n.stages _ _ _ = _
  simp only [Notice.stages,del,cap]
  split
  · rfl
  · rename_i e
    change ¬ (false || false || BookProhibit.clear law pact == some false) = true at e
    simp [h] at e

theorem pendingStages (pos : 0 < k) (nw : 0 < w) (h : BookProhibit.clear law pact ≠ some false) :
    (req k z w s law pact).stages (l k z s) (day 20) buyer = .ok [stage k (req k z w s law pact) (BookProhibit.clear law pact)] := by
  let n := req k z w s law pact
  have del : n.delivered = some (day 20) := rfl
  have a : (l k z s).findDuty n.active.target = .ok (counter k s) := rfl
  have b : (l k z s).findDuty n.passive.target = .ok (base k) := rfl
  have x : (counter k s).range n.active.extent = .ok (region k) :=
    range _ _ _ _ _ (Nat.zero_le _) (Nat.le_refl _)
  have y : (base k).range n.passive.extent = .ok (region (30*k)) :=
    range _ _ _ _ _ (Nat.zero_le _) (by omega)
  have cap : (n.limit == some 0) = false := by
    change (some w == some 0) = false
    simp [Nat.ne_of_gt nw]
  change n.stages _ _ _ = _
  simp only [Notice.stages,del,cap,a,b,x,y,cal k z w s law pact,okBind,doneBind]
  split
  · rename_i e
    change (false || false || BookProhibit.clear law pact == some false) = true at e
    simp [h] at e
  split
  · rename_i e
    cases s <;> exact Bool.noConfusion (show false = true from e)
  erw [feed (passiveDate (290*k))]
  have cond : (decide (0 < max 0 (min k (0+k))) &&
      decide (0 < max 0 (min (30*k) (0+290*k))) && !false) = true := by
    simp [pos,Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
  cases s
  · apply runLast
    split
    · rename_i e; exact Bool.noConfusion (show false = true from e)
    split
    · change (Except.ok (.yield [⟨n,BookProhibit.clear law pact,day 12,day 20,
          ⟨0,max 0 (min k (0+k))⟩,⟨0,max 0 (min (30*k) (0+290*k))⟩⟩]) : Calc (ForInStep Scan)) = _
      simp [Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
      rfl
    · rename_i e; exact False.elim (e cond)
  · apply runTwo
    · split
      · rfl
      split
      · rename_i e
        have no : (decide (0 < max 0 (min k 0)) &&
            decide (0 < max 0 (min (30*k) (0+290*k))) && !false) = false := by simp
        exact Bool.noConfusion (no.symm.trans e)
      · rfl
    split
    · rename_i e; exact Bool.noConfusion (show false = true from e)
    split
    · change (Except.ok (.yield [⟨n,BookProhibit.clear law pact,day 12,day 20,
          ⟨0,max 0 (min k (0+k))⟩,⟨0,max 0 (min (30*k) (0+290*k))⟩⟩]) : Calc (ForInStep Scan)) = _
      simp [Nat.min_eq_left (show 30*k ≤ 290*k by omega)]
      rfl
    · rename_i e; exact False.elim (e cond)

end Obligations.Audit.BookClaimPolicy
