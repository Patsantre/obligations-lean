import Audit.BookOrderMixedInterAgainstPoolLiveCursor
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
structure Reduction where
  id : String
  date : Moment
  part : Portion

inductive Action (P : Type) where
  | assign (x : Next P)
  | pay (x : PaymentRow P)
  | cancel (x : Reduction)

def time : Action P → Moment
  | .assign x => x.proposal.move.effective
  | .pay x => x.time
  | .cancel x => x.date

variable {n : Nat}
def reduce (z : Cursor P n) (x : Reduction) :=
  let amount := x.part.hi - x.part.lo
  if x.part.lo < x.part.hi ∧ inside x.part z.stock.held = true ∧ amount ≤ z.state.account.holderBalance
  then check (Cursor.mk {z.state with account := z.state.account.credit amount}
      (offset z.stock x.date x.id x.part))
  else none

theorem reduced (z y : Cursor P n) (x : Reduction) (h : valid z) (run : reduce z x = some y) :
    valid y ∧ y.state.account.holderBalance + (x.part.hi - x.part.lo) = z.state.account.holderBalance ∧
    y.state.account.retained = z.state.account.retained ∧
    y.state.account.assigneeReceipts = z.state.account.assigneeReceipts ∧
    y.state.account.otherUnapplied = z.state.account.otherUnapplied := by
  unfold reduce at run
  dsimp only at run
  split at run
  · rename_i cond
    obtain ⟨a,b,c⟩ := cond
    obtain ⟨bal,rfl⟩ := (checked ..).mp run
    refine ⟨⟨bal,fun u => ?_⟩,?_,rfl,rfl,?_⟩
    · rw [offsetUnits _ _ _ _ a b u (by rw [h.2]; split <;> omega),h.2]
    · simp [ClaimTransfer.Account.credit,ClaimTransfer.Account.holderBalance] at c ⊢
      omega
    simp [ClaimTransfer.Account.credit,Nat.min_eq_right c]
  contradiction

variable (f : Price P) (z : Reading f)
def transferStock (x : Next P) (s : History P f.chain.base.claim.quantity) :=
  let old := z.state.account
  let fresh := s.account
  let shares := if z.state.stages.isEmpty then divide z.stock (old.remaining-fresh.retained) else z.stock
  charge shares .identity x.proposal.move.effective x.proposal.id (fresh.byIdentity-old.byIdentity) 0

def paymentStock (x : PaymentRow P) (s : History P f.chain.base.claim.quantity) :=
  let old := z.state.account
  let fresh := s.account
  charge z.stock .cash x.time x.id (old.holderBalance-fresh.holderBalance) (old.retained-fresh.retained)

def advance : Action P → Option (Reading f)
  | .cancel x => reduce z x
  | .assign x => do
    let s ← (f.chain.applyMove z.state x).toOption
    check ⟨s,transferStock f z x s⟩
  | .pay x => do
    let s ← (f.chain.post z.state x).toOption
    check ⟨s,paymentStock f z x s⟩

theorem advance_valid (x : Action P) (y : Reading f) (h : valid z)
    (run : advance f z x = some y) : valid y := by
  cases x with
  | cancel x => exact (reduced z y x h run).1
  | assign x =>
    cases e : f.chain.applyMove z.state x with
    | error => simp [advance,e,Except.toOption] at run
    | ok s =>
      simp [advance,e,Except.toOption,checked] at run
      obtain ⟨bal,rfl⟩ := run
      refine ⟨bal,fun u => ?_⟩
      simp only [transferStock,chargeUnits]
      split <;> simp only [divideUnits,h.2]
  | pay x =>
    cases e : f.chain.post z.state x with
    | error => simp [advance,e,Except.toOption] at run
    | ok s =>
      simp [advance,e,Except.toOption,checked] at run
      obtain ⟨bal,rfl⟩ := run
      exact ⟨bal,fun u => (chargeUnits ..).trans (h.2 u)⟩
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
