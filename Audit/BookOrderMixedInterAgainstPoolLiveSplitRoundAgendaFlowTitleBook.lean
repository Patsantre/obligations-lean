import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleLots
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
abbrev Rights (P : Type) := Key P → Lots P

def original (k : Key P) := k.2.2.2

def start (w : Flow.State P) : Rights P := fun k => [(original k,claimsFor k w.debts)]

def valid (w : Flow.State P) (r : Rights P) := ∀ k, total (r k) = claimsFor k w.debts

theorem initial (w : Flow.State P) : valid w (start w) := fun _ => rfl

structure Deed (P : Type) where
  id : String
  key : Key P
  seller : P
  buyer : P
  units : Nat

def refundable (k : Key P) := k.2.1 == .refund || k.2.1 == .excess

def debit (r : Rights P) (k : Key P) (p : P) (n : Nat) : Rights P :=
  fun i => if i = k then put p (balance p (r k) - n) (r k) else r i

def moveRight (r : Rights P) (d : Deed P) : Rights P :=
  let t := debit r d.key d.seller d.units
  fun k => if k = d.key then (d.buyer,d.units) :: t k else t k

theorem debit_total (r : Rights P) (k : Key P) (p : P) (n : Nat)
    (h : n ≤ balance p (r k)) (i : Key P) :
    total (debit r k p n i) + (if i = k then n else 0) = total (r i) := by
  by_cases e : i = k
  · subst i
    simp only [debit,↓reduceIte]
    have := put_total p (balance p (r k) - n) (r k)
    omega
  simp [debit,e]

theorem debit_exact (r : Rights P) (k : Key P) (p : P) (n : Nat)
    (h : n ≤ balance p (r k)) (i : Key P) (q : P) :
    balance q (debit r k p n i) + (if i = k ∧ q = p then n else 0) = balance q (r i) := by
  by_cases e : i = k
  · subst i
    simp only [debit,↓reduceIte,put_balance,true_and]
    split <;> first | subst q; omega | omega
  simp [debit,e]

theorem deed_exact (r : Rights P) (d : Deed P) (h : d.units ≤ balance d.seller (r d.key))
    (i : Key P) (p : P) :
    total (moveRight r d i) = total (r i) ∧
    balance p (moveRight r d i) + (if i = d.key ∧ p = d.seller then d.units else 0) =
      balance p (r i) + (if i = d.key ∧ p = d.buyer then d.units else 0) := by
  have a := debit_total _ _ _ _ h i
  have b := debit_exact _ _ _ _ h i p
  by_cases e : i = d.key
  · subst i
    simp only [moveRight,total,balance,BatchPayments.sum,↓reduceIte,true_and] at a b ⊢
    simp only [eq_comm (a := d.buyer) (b := p)]
    constructor <;> omega
  simp [moveRight,e,debit]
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
