import Audit.BookClaimCredits
namespace Obligations.Audit.BookClaimCreditsPosition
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

open BookClaimCredits
theorem atTime (key : Key) (n start cut : Nat) (side : Side) (xs ys : List Event)
    (opened : side.reached (day cut) (day start) = true)
    (seen : (day 20).before (day cut) = false)
    (ok : ∀ e ∈ xs, ready (plain key n start 20 xs) side (day cut) e)
    (filtered : prior side (day cut) xs = ys) (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ n) :
    ∃ v, (plain key n start 20 xs).position p (day cut) (day 20) side = .ok v ∧
      v.outstanding = left p ys := by
  let c := plain key n start 20 xs
  obtain ⟨v,h,eq⟩ := extract c (day cut) side c.ends [] ok (fun _ m _ => .inl m)
  change prior side (day cut) c.ends = ys at filtered
  rw [filtered,List.append_nil] at eq
  have past : c.schedule.completeThrough.before (day cut) = false := seen
  have range : (decide (p.hi < p.lo) || decide (p.hi > c.schedule.units)) = false := by
    change (decide (p.hi < p.lo) || decide (p.hi > n)) = false
    simp [Nat.not_lt.mpr lo,Nat.not_lt.mpr hi]
  have windows : (!c.interruptions.isEmpty) = false := rfl
  change ∃ v, c.position p (day cut) (day 20) side = .ok v ∧ _
  let q : Portion := ⟨max p.lo (min n 0),min p.hi (max (min n 0)
      (if side.reached (day cut) (day start) then n else 0))⟩
  have same : q = p := by simp [q,opened,Nat.min_eq_left hi]
  by_cases empty : ys = []
  · rw [empty] at eq ⊢
    simp only [Case.position,Case.boundedPosition,Case.accountedPosition,seen,past,range,
      Bool.false_eq_true,if_false,windows,h,bind,Except.bind,pure,Except.pure,eq,
      show c.barriers = [] from rfl,List.forIn_nil]
    refine ⟨_,rfl,?_⟩
    change q.hi-q.lo-q.covered [] = left p []
    rw [same]
    unfold left
    rw [covered_ext p [] [⟨0,0⟩] (by intros; simp [Portion.has])]
    rfl
  have yes : ys.reverse.isEmpty = false := by
    cases e : ys.reverse with
    | nil => exact False.elim (empty (by simpa using congrArg List.reverse e))
    | cons => rfl
  simp only [Case.position,Case.boundedPosition,Case.accountedPosition,seen,past,range,
    Bool.false_eq_true,if_false,windows,h,bind,Except.bind,pure,Except.pure,eq,
    show c.barriers = [] from rfl,List.forIn_nil,List.append_nil,yes,Bool.false_and,Bool.not_false,if_true]
  split
  · rename_i bad
    have diff (x y : Nat) (h : (x != y) = true) (same : x = y) : False := by simp [same] at h
    exact False.elim (diff _ _ bad rfl)
  · refine ⟨_,rfl,?_⟩
    change left q ys = left p ys
    rw [same]

end Obligations.Audit.BookClaimCreditsPosition
