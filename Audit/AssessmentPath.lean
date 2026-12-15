import Audit.AssessmentRoute

namespace Obligations.Audit.AssessmentPath
open AssignedSetoff PostingReady AssessmentRoute
open Surety (Moment)
open Discharge (Book Duty)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

private theorem take {α β γ : Type} {x : Except Issue α} {k : α → Except Issue β}
    {f : β → γ} {y : γ} (ok : (x >>= k).map f = .ok y) :
    ∃ a, x = .ok a ∧ (k a).map f = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

private theorem raw {α ε : Type} {x : Except ε α} {f : ε → Issue} {y : α}
    (h : x.mapError f = .ok y) : x = .ok y := by
  cases x <;> simp [Except.mapError] at h ⊢
  exact h

private theorem bindOk {α β : Type} (x : α) (k : α → Except Issue β) :
    (Except.ok x >>= k) = k x := rfl

set_option maxHeartbeats 4500000 in
theorem advance (c : ClaimTransfer.Denominated P I) (b : Book String P)
    (basis : Basis P) (n : Setoff.Notice P) (cut : Moment)
    (delivery : n.delivered = some cut) (ok : AssessmentReady.compatible c b basis n)
    (s) (state : c.chain.atTime cut = .ok s)
    (g d) (snap : c.snapshot cut = .ok (some g,d))
    (addr : n.recipient = s.account.holder) (valid : invalid c basis n = false)
    (live : closed cut s.account.holderBalance g d = false)
    (later : ¬future cut b basis n)
    (reading : Reading) (awareness) (scope : EarlyScope) (r : Result P)
    (run : assessOn c b basis n reading awareness scope = .ok (some r)) :
    ∃ counter, b.findDuty n.active.target = .ok counter ∧
      counter.case.schedule.opens.before basis.arisen = false ∧
      cut.before counter.case.schedule.opens = false ∧
      ∃ asked range dates, counter.range n.active.extent = .ok asked ∧
        d.range n.passive.extent = .ok range ∧
        ClaimTransfer.Defences.originalNoticeDates c.chain cut {awareness} = .ok dates := by
  obtain ⟨cash,money,target,term,subject,identity,collision⟩ := ok
  unfold priceCollision at collision
  rw [assessAt_eq _ _ _ _ _ _ _ cut delivery] at run
  unfold assessAt at run
  obtain ⟨unit,eq⟩ : ∃ unit, c.price.subject = .money unit := by
    cases h : c.price.subject <;> simp [h] at money ⊢
  simp only [cash,eq,target,term,subject,identity,beq_self_eq_true,bne_self_eq_false,
    Bool.not_true,Bool.false_or,collision,Bool.false_eq_true,dif_neg,not_false_eq_true] at run
  rw [AssessmentReady.cert_ok _ _ _ s (by rw [state]; rfl),bindOk] at run
  rw [AssessmentReady.cert_ok _ _ _ (some g,d) (by rw [snap]; rfl),bindOk] at run
  rw [AssessmentReady.cert_ok _ _ _ (initialLedger {b with duties := d :: b.duties} n cut) (by rfl),bindOk] at run
  unfold invalid at valid
  unfold closed at live
  simp only [dif_pos addr,valid,live,Bool.false_eq_true,if_false,pure,Except.pure,bindOk] at run
  obtain ⟨found,_,rest⟩ := take run
  have find : b.findDuty n.active.target = .ok found.val := found.property
  cases order : found.val.case.schedule.opens.before basis.arisen with
  | true =>
    simp only [order,if_true] at rest
    contradiction
  | false =>
    have opened : cut.before found.val.case.schedule.opens = false := by
      cases h : cut.before found.val.case.schedule.opens
      · rfl
      exact False.elim (later ⟨_,find,order,h⟩)
    simp only [order,opened,Bool.false_eq_true,if_false,pure,Except.pure,bindOk] at rest
    obtain ⟨asked,x,more⟩ := take rest
    obtain ⟨range,y,tail⟩ := take more
    obtain ⟨dates,z,_⟩ := take tail
    exact ⟨_,find,order,opened,asked,range,dates,raw x,raw y,raw z⟩

end Obligations.Audit.AssessmentPath
