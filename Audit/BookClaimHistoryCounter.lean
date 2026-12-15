import Audit.BookClaimHistoryBalance
namespace Obligations.Audit.BookClaimHistoryCounter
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
variable (k z : Nat) (s : Timing) (law pact : Option Bool)

theorem empty (start : Nat) (op : Side.atEvent.reached (day 20) (day start) = true) :
    ∃ v, (plain reverseKey k start 20 []).position ⟨0,k⟩ (day 20) (day 20) = .ok v ∧
      v.outstanding = k := by
  let c := plain reverseKey k start 20 []
  have past : (day 20).before (day 20) = false := rfl
  have range : (decide (k < 0) || decide (k > k)) = false := by simp
  have stamp : c.schedule.completeThrough = day 20 := rfl
  have units : c.schedule.units = k := rfl
  have windows : (!c.interruptions.isEmpty) = false := rfl
  change ∃ v, c.position ⟨0,k⟩ (day 20) (day 20) = .ok v ∧ _
  have cls : ∃ v, c.classifyEnds (day 20) (day 20) .atEvent c.ends [] []
      (fun _ m _ => .inl m) = .ok v ∧ v.val = ([],[]) := ⟨_,rfl,rfl⟩
  obtain ⟨v,h,eq⟩ := cls
  simp only [Delay.Case.position,Delay.Case.boundedPosition,Delay.Case.accountedPosition,
    stamp,past,units,range,Bool.false_eq_true,if_false,windows,h,bind,Except.bind,pure,Except.pure,eq,
    show c.barriers = [] from rfl,List.forIn_nil,Bool.true_and,Bool.not_true]
  refine ⟨_,rfl,?_⟩
  let q : Portion := ⟨max 0 (min k 0),min k (max (min k 0)
      (if Side.atEvent.reached (day 20) (day start) then k else 0))⟩
  change q.hi-q.lo-q.covered [] = k
  have same : q = ⟨0,k⟩ := by simp [q,op]
  rw [same,covered_ext _ [] [⟨0,0⟩] (by intros; simp [Portion.has]),covered_single ⟨0,k⟩ _ (Nat.zero_le _)]
  simp

theorem counter (pos : 0 < k) (le : z ≤ 29*k) :
    (ledger k z s law pact).remaining reverseKey (day 20) (day 20) = .ok k := by
  have hist := (BookClaimHistoryRead.read k z s law pact pos le).2.2.2.2
  unfold snapshot at hist
  have found : (ledger k z s law pact).findDuty reverseKey = .ok (duty reverseKey k (basisDay s)) := rfl
  obtain ⟨v,h,eq⟩ := empty k (basisDay s) (by cases s <;> rfl)
  change (finish (entered (duty reverseKey k (basisDay s)) []) 20).position
    ⟨0,k⟩ (day 20) (day 20) = .ok v at h
  simp only [Book.remaining,found,hist,whole,h,eq,bind,Except.bind,pure,Except.pure]

end Obligations.Audit.BookClaimHistoryCounter
