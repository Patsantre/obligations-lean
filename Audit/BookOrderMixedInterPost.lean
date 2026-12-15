import Audit.BookOrderMixedInterSafety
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

open BatchPayments (step post)
open BatchSettlement (opening)
open BatchTimeline (matchesPayment)
variable (ns : Notices P) (b : Ledger P) (p : Ticket P)
local notation "t" => p.payment.stamp
local notation "pay" => p.payment.payment

def executed (r : Relation) (x : Answer) :=
  ∃ l, partialRun p b ns r l ∧ step t t (opening t t l) pay x ∧
    ∃ next, partialRun p (write b p.payment x) ns r next ∧ matchesPayment p.payment x next

def debit (k : Answer → Constraint) : Constraint :=
  inspect p b ns fun l =>
    match post t (opening t t l) pay with
    | none => constant false
    | some x => inspect p (write b p.payment x) ns fun next =>
      if matchesPayment p.payment x next then k x else constant false

theorem debit_exact {r : Relation} (hr : chronological r) (k : Answer → Constraint) :
    (debit ns b p k).run r = true ↔ ∃ x, executed ns b p r x ∧ (k x).run r = true := by
  have clock : (t).before t = false := by simp [Moment.before]
  rw [debit,inspect_exact _ _ _ hr]
  constructor
  · rintro ⟨l,m,h⟩
    cases e : post t (opening t t l) pay with
    | none => simp [e,constant] at h
    | some x =>
      simp only [e,inspect_exact _ _ _ hr] at h
      obtain ⟨next,n,q⟩ := h
      split at q
      · rename_i yes
        exact ⟨x,⟨l,m,(BatchPayments.post_exact _ _ _ _ clock _).mp e,next,n,yes⟩,q⟩
      contradiction
  rintro ⟨x,⟨l,m,s,next,n,h⟩,q⟩
  refine ⟨l,m,?_⟩
  simp only [(BatchPayments.post_exact _ _ _ _ clock _).mpr s,inspect_exact _ _ _ hr]
  exact ⟨next,n,by simpa only [if_pos h] using q⟩

theorem debit_unique {r : Relation} (hr : chronological r) {x y : Answer}
    (m : executed ns b p r x) (n : executed ns b p r y) : x = y := by
  obtain ⟨l,h,s,_⟩ := m
  obtain ⟨z,k,d,_⟩ := n
  cases single p b ns hr h k
  have clock : (t).before t = false := by simp [Moment.before]
  exact Option.some.inj (((BatchPayments.post_exact _ _ _ _ clock _).mpr s).symm.trans
    ((BatchPayments.post_exact _ _ _ _ clock _).mpr d))

theorem legacy {r : Relation} {x : Answer} (h : BatchTimeline.accepted ns b p.payment x)
    (left : ∀ ys, trace b ns t r ys → ∀ s ∈ ys, earlierThan r p s = true)
    (right : ∀ ys, trace (write b p.payment x) ns t r ys → ∀ s ∈ ys, earlierThan r p s = true)
    (priorL : ∀ xs, noticeStages b ns t = .ok xs → precedes r (byDecision xs) = true)
    (priorR : ∀ xs, noticeStages (write b p.payment x) ns t = .ok xs →
      precedes r (byDecision xs) = true) : executed ns b p r x := by
  obtain ⟨l,next,a,s,c,d⟩ := h
  exact ⟨l,(completeAt _ _ _ left).mpr (baseline _ _ _ a _ priorL),s,
    next,(completeAt _ _ _ right).mpr (baseline _ _ _ c _ priorR),d⟩

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
