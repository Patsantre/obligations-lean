import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateSplit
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
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
structure Posting (P : Type) where
  number : Nat
  request : Funds.Transfer P
  order : Order P
  part : Portion P
  credited : Bool

def tender (p : Posting P) := p.request.units
def paid (p : Posting P) := if p.credited then tender p else 0
def mistaken (p : Posting P) := if p.credited then 0 else tender p
def onward (p : Posting P) :=
  if p.order.actual = p.part.holder then 0
  else (ClaimTransfer.AtOld.mk (paid p) (mistaken p) 0 0 (mistaken p)).owed p.order.collection 0

def pay (f : CaseFile P) (c : Clock) (w : Inventory P) (i : Nat)
    (x : Funds.Transfer P) (o : Order P) : Option (Posting P × Inventory P) := do
  let k := (paymentKey x,o.parent)
  let a ← w k
  if x.id != o.id || x.units == 0 || a.units < x.units || x.sender == o.actual then none else
    let ok ← protects f c (c (Flow.tag (i,.send x))) (paymentKey x) a.path a.holder o.actual
    let p : Posting P := ⟨i,x,o,a,ok⟩
    return (p,if ok then replaceAt w k {a with units := a.units - x.units} else w)

def correct (f : CaseFile P) (c : Clock) (p : Posting P) :=
  let x := p.request
  protects f c (c (Flow.tag (p.number,.send x))) (paymentKey x) p.part.path
    p.part.holder p.order.actual = some p.credited ∧
  x.id = p.order.id ∧ 0 < x.units ∧ x.units ≤ p.part.units ∧ x.sender ≠ p.order.actual

theorem payment_exact (f : CaseFile P) (c : Clock) (w z : Inventory P) (i : Nat)
    (x : Funds.Transfer P) (o : Order P) (p : Posting P)
    (h : pay f c w i x o = some (p,z)) :
    let k := (paymentKey x,o.parent)
    correct f c p ∧ p.request = x ∧ p.order = o ∧ p.number = i ∧ w k = some p.part ∧
    left z k + paid p = left w k ∧ (p.credited = false → z = w) ∧
    ∀ j, j ≠ k → z j = w j := by
  let k := (paymentKey x,o.parent)
  cases e : w k with
  | none => simp [pay,k,e] at h
  | some a =>
    simp only [pay,bind,Option.bind,e] at h
    split at h
    · contradiction
    rename_i pass
    simp at pass
    cases t : protects f c (c (Flow.tag (i,.send x))) (paymentKey x) a.path a.holder o.actual with
    | none => simp [t] at h
    | some ok =>
      simp [t] at h
      obtain ⟨rfl,rfl⟩ := h
      have pos : 0 < x.units := by have := pass.1.1.2; omega
      refine ⟨⟨t,pass.1.1.1,pos,pass.1.2,pass.2⟩,rfl,rfl,rfl,e,?_,?_,?_⟩
      · cases ok <;> simp only [left,paid,tender,replaceAt,↓reduceIte,Bool.false_eq_true,
          e,Option.map,Option.getD] <;> omega
      · cases ok <;> simp
      intro j ne
      cases ok <;> simp [replaceAt,ne]
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
