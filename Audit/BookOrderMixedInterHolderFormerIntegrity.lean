import Audit.BookOrderMixedInterHolderFormerAudit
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable {s : Sale P} {ns : Notices P} {seen : Moment} {b : Ledger P} {xs : Queue P}
    {r : Relation} {z : Record P}

theorem posted {ps ls : Lines P} {out : Setoff.Result P} (rt : Route ns seen b r ps xs ls out)
    (p : Ticket P) : p ∈ xs ↔ ∃ x, (p,x) ∈ ls := by
  induction rt with
  | finish => simp
  | post pick _ _ _ ih =>
    rw [removed pick,ih]
    simp [List.mem_cons,Prod.mk.injEq]
    constructor
    · rintro (e|⟨a,m⟩)
      · exact ⟨_,Or.inl ⟨e,rfl⟩⟩
      exact ⟨_,Or.inr m⟩
    rintro ⟨a,⟨e,_⟩|m⟩
    · exact .inl e
    exact .inr ⟨_,m⟩

theorem included (h : history s ns seen b xs r z) (p : Ticket P) :
    (∃ x, (p,x) ∈ z.lines) ↔ p ∈ xs ∧ result s p r = some true := by
  obtain ⟨_,_,u,v,_⟩ := h
  exact (posted v p).symm.trans (partitioned u p).1

theorem misdirected (h : history s ns seen b xs r z) (p : Ticket P) (m : p ∈ xs)
    (bad : result s p r = some false) : p ∈ z.wrong ∧ ∀ x, (p,x) ∉ z.lines := by
  refine ⟨(partitioned h.2.2.1 p).2.1.mpr ⟨m,bad⟩,fun x k => ?_⟩
  have yes := ((included h p).mp ⟨x,k⟩).2
  simp [bad] at yes

theorem unknown (p : Ticket P) (m : p ∈ xs) (indeterminate : result s p r = none) :
    ¬ history s ns seen b xs r z := fun h =>
  (partitioned h.2.2.1 p).2.2 m indeterminate

theorem withoutWrong (h : history s ns seen b xs r z)
    {ls : Lines P} {out : Setoff.Result P} (hr : chronological r)
    (rt : Route ns seen b r [] z.paid ls out) : z.lines = ls ∧ z.out = out :=
  uniqueRoute hr h.2.2.2.1 rt

theorem balanceSheet (h : history s ns seen b xs r z) (f : Ticket P → Nat) :
    BatchPayments.sum (fun l => f l.1) z.lines + BatchPayments.sum f z.wrong =
    BatchPayments.sum f xs := by
  rw [once h.2.2.2.1,counts h.2.2.1 f]

theorem residual (h : history s ns seen b xs r z) :
    BatchPayments.sum (fun l => l.2.1.total) z.lines +
    BatchPayments.sum (fun l => l.2.2 .unapplied) z.lines +
    BatchPayments.sum amount z.wrong = BatchPayments.sum amount xs :=
  conserved h.2.2.1 h.2.2.2.1
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
