import Audit.BookOrderMixedInterAmbiguity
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
namespace Bridge
open BatchPayments (Debt)

structure Keys (P : Type) where
  primary : BatchPayments.Debt P
  second : BatchPayments.Debt P
  counter : BatchPayments.Debt P

variable (ks : Keys P)
def valid :=
  ks.primary.contract ≠ ks.second.contract ∧
  ks.primary.debtor = ks.second.debtor ∧ ks.primary.creditor = ks.second.creditor ∧
  ks.primary.debtor = ks.counter.creditor ∧ ks.primary.creditor = ks.counter.debtor ∧
  ks.primary.debtor ≠ ks.primary.creditor

instance : Decidable (valid ks) := by unfold valid; infer_instance

def money (p : Ticket P) : Option Chain.Entry := do
  let q := p.payment.payment
  if q.first != ks.primary || q.second != ks.second then none else
    let o ← (q.facts.order p.payment.stamp.day).toOption
    pure (.pay ⟨p.number,p.payment.stamp,q.cash⟩ o)

def corresponding (s : Stage P) :=
  let a := s.notice.active.target
  let p := s.notice.passive.target
  (a == ks.primary && p == ks.counter) || (p == ks.primary && a == ks.counter)

def writeOff (bound : Nat) (s : Stage P) : Option Chain.Entry :=
  if corresponding ks s && s.permitted == some true && s.notice.delivered == some s.decision then
    some (.offset s.decision s.notice.id (s.notice.limit.getD bound))
  else none

theorem money_exact (p : Ticket P) (e : Chain.Entry) :
    money ks p = some e ↔
      p.payment.payment.first = ks.primary ∧ p.payment.payment.second = ks.second ∧
      ∃ o, p.payment.payment.facts.order p.payment.stamp.day = .ok o ∧
        e = .pay ⟨p.number,p.payment.stamp,p.payment.payment.cash⟩ o := by
  cases h : p.payment.payment.facts.order p.payment.stamp.day <;>
    simp [money,h,Except.toOption] <;> split <;> simp_all [eq_comm]
  intro x y
  rename_i a
  exact (a.elim (fun f => f x) (fun f => f y)).elim

theorem writeOff_exact (bound : Nat) (s : Stage P) (e : Chain.Entry) :
    writeOff ks bound s = some e ↔
      ((s.notice.active.target = ks.primary ∧ s.notice.passive.target = ks.counter) ∨
       (s.notice.passive.target = ks.primary ∧ s.notice.active.target = ks.counter)) ∧
      s.permitted = some true ∧ s.notice.delivered = some s.decision ∧
      e = .offset s.decision s.notice.id (s.notice.limit.getD bound) := by
  unfold writeOff
  split
  · rename_i h
    simp only [corresponding,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [and_iff_right h.1.1,and_iff_right h.1.2,and_iff_right h.2,Option.some.injEq,eq_comm]
  rename_i h
  simp only [corresponding,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  exact iff_of_false (by simp) (fun a => h ⟨⟨a.1,a.2.1⟩,a.2.2.1⟩)

theorem money_key {p : Ticket P} {e : Chain.Entry} (h : money ks p = some e) :
    Chain.key e = point p ∧ Chain.cashIn e = p.payment.payment.cash := by
  obtain ⟨_,_,_,_,rfl⟩ := (money_exact ..).mp h
  exact ⟨rfl,rfl⟩

theorem document_key {s : Stage P} {e : Chain.Entry} {bound : Nat}
    (h : writeOff ks bound s = some e) :
    ∃ t, s.notice.delivered = some t ∧ t = s.decision ∧ Chain.key e = delivery s.notice.id t := by
  obtain ⟨_,_,d,rfl⟩ := (writeOff_exact ..).mp h
  exact ⟨_,d,rfl,rfl⟩

def balances (book : Ledger P) (t : Moment) (used unused : Nat) : Option Chain.State := do
  let x ← (book.remaining ks.primary t t).toOption
  let y ← (book.remaining ks.second t t).toOption
  let z ← (book.remaining ks.counter t t).toOption
  return ⟨⟨x,y⟩,z,used,unused⟩

def report (t : Moment) (ls : Lines P) (out : Setoff.Result P) :=
  balances ks out.book t (BatchPayments.sum (·.units) out.entries)
    (BatchPayments.sum (fun z => z.2.2 .unapplied) ls)

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
