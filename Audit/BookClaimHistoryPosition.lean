import Audit.BookClaimHistoryRead
import Audit.PortionPartitionConsistency
namespace Obligations.Audit.BookClaimHistoryPosition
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

open Delay
open Surety (Moment)

def good (c : Hist) (t : Moment) (e : Event) :=
  (e.ref != c.schedule.ref || !Side.atEvent.reached t e.when) = false ∧
  (decide (e.part.hi < e.part.lo) || decide (e.part.hi > c.schedule.units)) = false ∧
  c.ends.any (fun y => y.ref == e.ref && y.id == e.id && Side.atEvent.reached t y.when && y != e) = false ∧
  e.established.atTime (day 20) = some true

theorem classify (c : Hist) (t : Moment) (xs acc : List Event)
    (ok : ∀ e ∈ xs, good c t e)
    (all : ∀ e ∈ c.ends, c.confirmedAt t (day 20) .atEvent e → e ∈ xs ∨ e ∈ acc) :
    ∃ v, c.classifyEnds t (day 20) .atEvent xs acc [] all = .ok v ∧
      v.val = (xs.reverse ++ acc,[]) := by
  induction xs generalizing acc with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨a,b,f,h⟩ := ok e (.head _)
    rw [Case.classifyEnds]
    simp only [a,b,f,Bool.false_eq_true,if_false,dif_neg,not_false_eq_true,
      bind,Except.bind,pure,Except.pure,List.reverse_cons,List.append_assoc,List.singleton_append]
    split <;> rename_i eq <;> rw [h] at eq <;> try contradiction
    apply ih _ (fun y m => ok y (.tail _ m))

def plain (key : Key) (n start stamp : Nat) (xs : List Event) : Hist :=
  { BookClaimHistoryRun.finish (duty key n start).case stamp with ends := xs }

def left (q : Portion) (xs : List Event) :=
  q.hi-q.lo-q.covered (⟨0,0⟩ :: xs.reverse.map (·.part))

theorem position (key : Key) (n start cut : Nat) (xs : List Event)
    (opened : Side.atEvent.reached (day cut) (day start) = true)
    (seen : (day 20).before (day cut) = false)
    (ok : ∀ e ∈ xs, good (plain key n start cut xs) (day cut) e)
    (nonempty : xs ≠ []) (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ n) :
    ∃ v, (plain key n start cut xs).position p (day cut) (day 20) = .ok v ∧
      v.outstanding = left p xs := by
  let c := plain key n start cut xs
  obtain ⟨v,h,eq⟩ := classify c (day cut) c.ends [] ok (fun _ m _ => .inl m)
  have past : c.schedule.completeThrough.before (day cut) = false := by
    change (day cut).before (day cut) = false
    simp [day,Surety.Moment.before]
  have range : (decide (p.hi < p.lo) || decide (p.hi > c.schedule.units)) = false := by
    change (decide (p.hi < p.lo) || decide (p.hi > n)) = false
    simp [Nat.not_lt.mpr lo,Nat.not_lt.mpr hi]
  have windows : (!c.interruptions.isEmpty) = false := rfl
  have yes : c.ends.reverse.isEmpty = false := by
    change xs.reverse.isEmpty = false
    cases e : xs.reverse with
    | nil => exact False.elim (nonempty (by simpa using congrArg List.reverse e))
    | cons => rfl
  change ∃ v, c.position p (day cut) (day 20) = .ok v ∧ _
  simp only [Case.position,Case.boundedPosition,Case.accountedPosition,seen,past,range,
    Bool.false_eq_true,if_false,windows,h,bind,Except.bind,pure,Except.pure,eq,
    show c.barriers = [] from rfl,List.forIn_nil,List.append_nil,yes,Bool.false_and,Bool.not_false,if_true]
  split
  · rename_i bad
    have diff (x y : Nat) (h : (x != y) = true) (same : x = y) : False := by simp [same] at h
    exact False.elim (diff _ _ bad rfl)
  · refine ⟨_,rfl,?_⟩
    let q : Portion := ⟨max p.lo (min n 0),min p.hi (max (min n 0)
      (if Side.atEvent.reached (day cut) (day start) then n else 0))⟩
    change left q xs = left p xs
    have same : q = p := by
      simp [q,opened,Nat.min_eq_left hi]
    rw [same]

end Obligations.Audit.BookClaimHistoryPosition
