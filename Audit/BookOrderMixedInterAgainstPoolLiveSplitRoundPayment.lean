import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundRoute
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
structure Wire (P : Type) where
  id : String
  time : Moment
  holder : P
  payment : ClaimTransfer.Payment P Setoff.Subject

def accepts (b : Base P) (w : Journal P) (letters : List (Letter P)) (x : Wire P) (u : Nat) :
    Option Bool := do
  let path := route b w u
  let f := (extend b letters path).origin.history.price
  let advice ← (f.chain.possibleInstructions path x.time).toOption
  let who := x.payment.recipient
  (ClaimTransfer.consistentNotice (advice.map fun a =>
    a.notifiedPayee == who || a.mayAlsoPay == some who)).toOption

def protectedAt (b : Base P) (w : Journal P) (letters : List (Letter P)) (x : Wire P) :
    Option Bool := do
  if x.payment.recipient == x.holder then return true
  let ps := (splitAt (owned x.holder w.page.record.sheet.lots) x.payment.quantity).1
  let results ← (samples b w ps).mapM (accepts b w letters x)
  (ClaimTransfer.consistentNotice results).toOption

def applyCash (w : Journal P) (x : Wire P) (ok : Bool) :=
  let r := w.page.record
  let sent := x.payment.quantity
  let due := min sent (amount x.holder r.sheet)
  let paid := if ok then due else 0
  let item : Receipt P := ⟨x.id,x.time,x.holder,x.payment.recipient,sent,paid,due-paid,sent-due⟩
  let sheet := if ok then move r.sheet x.holder paid (.extinguish .cash x.time x.id) else r.sheet
  let next := {r with sheet,through := x.time,seen := x.id :: r.seen}
  {w with page := {w.page with record := next},receipts := item :: w.receipts}

def receive (b : Base P) (w : Journal P) (letters : List (Letter P)) (x : Wire P) :
    Option (Journal P) := do
  let c := b.origin.history.price.chain.base.claim
  let r := w.page.record
  let p := x.payment
  if p.payer != c.debtor || p.item != c.item || p.representsHolder || p.payer == p.recipient ||
     !r.through.before x.time || r.seen.contains x.id || p.quantity == 0 then none else
  if amount x.holder r.sheet == 0 then return applyCash w x false
  let ok ← protectedAt b w letters x
  return applyCash w x ok

def balanced (r : Receipt P) := r.credited + r.misdirected + r.excess = r.tender

theorem cash_safe (w : Journal P) (x : Wire P) (ok : Bool) {n : Nat}
    (v : sound n w.page.record.sheet) :
    let z := applyCash w x ok
    sound n z.page.record.sheet ∧ z.page.core = w.page.core ∧
    ∃ r, z.receipts = r :: w.receipts ∧ balanced r ∧
      amount x.holder z.page.record.sheet + r.credited = amount x.holder w.page.record.sheet ∧
      r.excess = x.payment.quantity - amount x.holder w.page.record.sheet ∧
      ∀ p, p ≠ x.holder → owned p z.page.record.sheet.lots = owned p w.page.record.sheet.lots := by
  cases ok
  · refine ⟨v,rfl,_,rfl,?_,rfl,?_,fun _ _ => rfl⟩ <;> simp [balanced] <;> omega
  let a := min x.payment.quantity (amount x.holder w.page.record.sheet)
  obtain ⟨eq,_,other⟩ := paid w.page.record.sheet x.holder a .cash x.time x.id
  refine ⟨preserves _ x.holder a (.extinguish .cash x.time x.id) v,rfl,_,rfl,?_,?_,?_,other⟩
  · simp [balanced]; omega
  · exact (congrArg (· + a) eq).trans (Nat.sub_add_cancel (Nat.min_le_right ..))
  simp; omega
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
