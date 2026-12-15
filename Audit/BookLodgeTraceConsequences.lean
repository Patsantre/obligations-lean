import Audit.BookLodgeTraceResult
namespace Obligations.Audit.BookLodgeTrace
open Deposit BookLodging
variable {v : Venue} {day : Nat}

theorem effects (f : File) (q : Cash f.venue f.lodged) (h : calculate f = some q)
    (last : q.lastDay ≤ f.asOf) :
    q.credited f.asOf = credited (state q) f.principal ∧
    q.incomePaidTo f.asOf f.yield .sarbashProposal = income (state q) f.yield ∧
    (q.notified = true ↔ notified f.events) ∧ q.edition = .book2016 := by
  unfold calculate at h
  cases a : lodge .book2016 .money f.venue f.basis f.lodged f.principal with
  | none => simp [a] at h
  | some d =>
    have init : current d ∧ d.notified = false ∧ d.edition = .book2016 ∧ d.principal = f.principal := by
      unfold lodge at a
      split at a
      · cases a
        exact ⟨trivial,rfl,rfl,rfl⟩
      contradiction
    have r : replay d f.events = .ok q := by
      cases z : replay d f.events <;> simp [a,z,Except.toOption] at h
      rw [h]
    obtain ⟨x,y⟩ := at_cut q f.asOf f.yield last (replay_current d q _ init.1 r)
    obtain ⟨p,e,_⟩ := preserved r
    rw [p,init.2.2.2] at x
    exact ⟨x,y,by simpa [init.2.1] using notice d q _ r,e.trans init.2.2.1⟩

theorem refund {P I : Type} (q : Cash v day) (s : Sale P I)
    (within : q.principal ≤ s.priceRubles) (now deadline : Nat)
    (t : Nat) (after : day ≤ t) (paid : q.phase = .returned t after)
    (cut : t ≤ now) (pos : 0 < s.priceRubles) :
    q.credited now = 0 ∧ q.priceCondition s deadline now = false ∧
    q.priceClaim s within now false =
      some ⟨s.payment.debtor,s.payment.creditor,.perform (SaleAct.pay s.priceRubles)⟩ ∧
    q.priceClaim s within now true = none := by
  have z := actualReturnCancelsCredit q now t after (by simp [Entry.outcome,paid]) cut
  simp [Entry.priceCondition,Entry.priceClaim,z,Money.paymentDuty,Nat.ne_of_gt pos,
    Nat.not_le_of_gt pos]

theorem held_condition {P I : Type} (q : Cash v day) (s : Sale P I)
    (full : q.principal = s.priceRubles) (now deadline : Nat)
    (live : q.outcome = .held) (cut : day ≤ now) :
    q.priceCondition s deadline now = true ↔ day ≤ deadline := by
  simp [Entry.priceCondition,creditFromLodging q now live cut,full]

end Obligations.Audit.BookLodgeTrace
