import Audit.BookOrderMixedInterAgainstPoolPlan
import Audit.BookOrderMixedInterAgainstPoolLimits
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
abbrev Key (P : Type) := Target P
section
variable {A : Type}
def active (p : PlanData P A) := p.a.history.notice.active.target
def passive (p : PlanData P A) := p.a.history.notice.passive.target

def appendLegs (p : PlanData P A) : List Setoff.Match → Journal P
  | [] => []
  | m :: ms => ⟨active p,m.activePart⟩ :: ⟨passive p,m.passivePart⟩ :: appendLegs p ms

structure State (P : Type) where
  rows : Rows P
  journal : Journal P := []
  entries : List Setoff.Match := []

variable (p : PlanData P A) (w : State P)
def book : Ledger P := {AssignedExecution.book p.a p.duty with records := w.rows}

def post : Except AssignedSetoff.Issue (Setoff.Result P) :=
  match p.params with
  | none => .ok (PostingReady.initialLedger (book p w) p.a.history.notice p.a.cut)
  | some params => assess (book p w) p.a.history.notice p.a.cut p.a.reading.1 p.a.reading.2 params

def push (l : Setoff.Result P) : State P :=
  ⟨l.book.records,appendLegs p l.entries ++ w.journal,l.entries.reverse ++ w.entries⟩

def used (l : Setoff.Result P) := l.applied p.a.history.notice.id

end

variable (p : Plan P) (w : State P)
def valid (l : Setoff.Result P) :=
  let b := book p w
  let k := passive p
  let t := p.a.cut
  let u := used p l
  let prior := total k w.journal
  let whole := p.alone.retained + p.alone.holderBefore
  (sourceBook b [p.a.history.notice.id]).records = w.rows ∧
  active p ≠ k ∧ (∀ m ∈ l.entries, m.declaration = p.a.history.notice.id) ∧
  u ≤ p.alone.applied ∧ prior + u ≤ p.alone.holderBefore ∧
  (∃ i j, b.remaining (active p) t t = .ok i ∧ l.remaining (active p) t = .ok j ∧ j + u = i) ∧
  (∃ i j, b.remaining k t t = .ok i ∧ l.remaining k t = .ok j ∧
    j + u = i ∧ i + prior = whole)

def checkBalances (l : Setoff.Result P) :=
  let b := book p w
  let k := passive p
  let t := p.a.cut
  let u := used p l
  let prior := total k w.journal
  let whole := p.alone.retained + p.alone.holderBefore
  decide ((sourceBook b [p.a.history.notice.id]).records = w.rows ∧ active p ≠ k) &&
    l.entries.all (fun m => decide (m.declaration = p.a.history.notice.id)) &&
    decide (u ≤ p.alone.applied ∧ prior + u ≤ p.alone.holderBefore) &&
    (match b.remaining (active p) t t,l.remaining (active p) t with
      | .ok i,.ok j => decide (j + u = i)
      | _,_ => false) &&
    (match b.remaining k t t,l.remaining k t with
      | .ok i,.ok j => decide (j + u = i ∧ i + prior = whole)
      | _,_ => false)

theorem balances_exact (l : Setoff.Result P) : checkBalances p w l = true ↔ valid p w l := by
  simp only [checkBalances,valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  generalize (book p w).remaining (active p) p.a.cut p.a.cut = x
  generalize l.remaining (active p) p.a.cut = y
  generalize (book p w).remaining (passive p) p.a.cut p.a.cut = z
  generalize l.remaining (passive p) p.a.cut = t
  cases x <;> cases y <;> cases z <;> cases t <;> simp
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
