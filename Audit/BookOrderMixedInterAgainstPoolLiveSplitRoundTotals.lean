import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundJoint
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
def closed (c : Change P) : Nat :=
  match c.target with
  | .owner _ => 0
  | .extinguish .. => c.units

def openAmount (w : Journal P) := size (flatten w.page.record.sheet.lots)
def mergers (w : Journal P) := BatchPayments.sum (fun p => closed p.2) w.page.record.log
def credits (w : Journal P) := BatchPayments.sum Receipt.credited w.receipts
def offsets (w : Journal P) := BatchPayments.sum (fun l => used l.plan l.out) w.page.lines
def gross (w : Journal P) := openAmount w + mergers w + credits w + offsets w

theorem moved (w : Sheet P) (c : Change P) (cap : c.units ≤ amount c.source w) :
    size (flatten (effect w c).lots) + closed c = size (flatten w.lots) := by
  obtain ⟨a,n,d⟩ := c
  have p := partition a w.lots size rfl sizeAppend
  obtain ⟨i,j⟩ := sizes (owned a w.lots) n
  change n ≤ size (owned a w.lots) at cap
  cases d <;> simp only [effect,move,distribute,flatten,sizeAppend,closed] <;> omega

theorem trade_total (b : Base P) (w z : Journal P) (x : Sale P)
    (h : addSale b w x = some z) : gross z = gross w := by
  let file := localFile b.origin.history.price w.page.record.sheet x
  unfold addSale at h
  dsimp only at h
  split at h
  · contradiction
  cases e : trade b.origin.history.price w.page.record.sheet x with
  | none => simp [e] at h
  | some c =>
    cases g : (file.move (ClaimTransfer.Account.opening file.claim)).toOption <;>
      simp [e,show localFile b.origin.history.price w.page.record.sheet x = file from rfl,g] at h
    subst z
    have m := moved _ _ (trade_precise _ _ _ _ e).2.1
    simp only [gross,openAmount,mergers,credits,offsets,next,BatchPayments.sum]
    omega

theorem cash_total (w : Journal P) (x : Wire P) (ok : Bool) : gross (applyCash w x ok) = gross w := by
  cases ok
  · simp [gross,applyCash,openAmount,mergers,credits,offsets,BatchPayments.sum]
  let c : Change P := ⟨x.holder,min x.payment.quantity (amount x.holder w.page.record.sheet),
    .extinguish .cash x.time x.id⟩
  have m := moved w.page.record.sheet c (Nat.min_le_right ..)
  simp only [gross,applyCash,openAmount,mergers,credits,offsets,BatchPayments.sum,if_true,
    c,closed,effect] at m ⊢
  omega

theorem receipt_total (rs : List (Receipt P)) (h : ∀ r ∈ rs, balanced r) :
    BatchPayments.sum Receipt.tender rs = BatchPayments.sum Receipt.credited rs +
      BatchPayments.sum Receipt.misdirected rs + BatchPayments.sum Receipt.excess rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.forall_mem_cons] at h
    have eq := ih h.2
    have amt := h.1
    unfold balanced at amt
    simp only [BatchPayments.sum]
    omega
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
