import Audit.BookOrderMixedInterAgainstPoolLiveParts
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
inductive Reason where
  | cash | identity | offset
  deriving DecidableEq

structure Mark where
  reason : Reason
  date : Moment
  id : String
  part : Portion

structure Stock where
  held : Parts
  kept : Parts := []
  spent : List Mark := []

def spent (z : Stock) := z.spent.map Mark.part
def multiplicity (z : Stock) (u : Nat) :=
  hits u z.held + hits u z.kept + hits u (spent z)

def record (kind : Reason) (t : Moment) (id : String) (ps : Parts) :=
  ps.map fun p => Mark.mk kind t id p

def charge (z : Stock) (kind : Reason) (t : Moment) (id : String) (a b : Nat) : Stock :=
  let x := splitAt z.held a
  let y := splitAt z.kept b
  ⟨x.2,y.2,record kind t id (x.1 ++ y.1) ++ z.spent⟩

theorem recorded (kind : Reason) (t : Moment) (id : String) (ps : Parts) :
    (record kind t id ps).map Mark.part = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => exact congrArg (List.cons p) ih

theorem chargeUnits (z : Stock) (kind : Reason) (t : Moment) (id : String) (a b u : Nat) :
    multiplicity (charge z kind t id a b) u = multiplicity z u := by
  simp only [multiplicity,spent,charge,List.map_append,recorded,hitsAppend]
  have h := splitHits z.held a u
  have k := splitHits z.kept b u
  omega

def divide (z : Stock) (n : Nat) : Stock :=
  let s := splitAt z.held n
  ⟨s.1,s.2 ++ z.kept,z.spent⟩

theorem divideUnits (z : Stock) (n u : Nat) :
    multiplicity (divide z n) u = multiplicity z u := by
  simp only [multiplicity,spent,divide,hitsAppend]
  have h := splitHits z.held n u
  omega

def inside (x : Portion) (ps : Parts) :=
  ps.any fun p => decide (p.lo ≤ x.lo ∧ x.hi ≤ p.hi)

theorem insideHit (x : Portion) (ps : Parts) (ok : inside x ps = true)
    (u : Nat) (m : x.has u = true) : 0 < hits u ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    simp [inside] at ok
    rw [hits]
    rcases ok with h|k
    · have h' : p.has u = true := by simp [Portion.has] at m ⊢; omega
      simp [h']; omega
    have := ih (by simpa [inside] using k)
    omega

def offset (z : Stock) (t : Moment) (id : String) (x : Portion) : Stock :=
  {z with held := exclude x z.held,spent := ⟨.offset,t,id,x⟩ :: z.spent}

theorem offsetUnits (z : Stock) (t : Moment) (id : String) (x : Portion)
    (valid : x.lo < x.hi) (live : inside x z.held = true) (u : Nat) (one : multiplicity z u ≤ 1) :
    multiplicity (offset z t id x) u = multiplicity z u := by
  simp only [multiplicity,spent,offset,List.map,hits,excludeHits x (Nat.le_of_lt valid)] at one ⊢
  cases h : x.has u with
  | false => simp
  | true =>
    have := insideHit x z.held live u h
    simp; omega
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
