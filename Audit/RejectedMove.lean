import Audit.FirstAccount

namespace Obligations.Audit.RejectedMove
open ClaimTransfer GrantBound LedgerGrid OpeningRows
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem finding {n : Nat} (a b : Account String P n) (debtor : P) (rule : IdentityRule)
    (ok : a.afterAcquisition debtor rule = .ok b) : b.finding = a.finding := by
  simp only [Account.afterAcquisition,pure,Except.pure] at ok
  split at ok
  · cases ok; rfl
  cases rule <;> first | contradiction | cases ok <;> rfl

theorem failed (f : File String P I) (a b : Account String P f.claim.quantity)
    (ok : f.move a = .ok b) (bad : b.finding.passes = false) :
    b.discharged = a.discharged ∧ b.byIdentity = a.byIdentity := by
  simp only [File.move,pure,Except.pure,FileFlow.ok_bind] at ok
  obtain ⟨found,_,h⟩ := (FileFlow.bind_ok ..).mp ok
  cases pass : found.passes with
  | false =>
    simp only [pass,Bool.not_false,if_true] at h
    cases h
    exact ⟨rfl,rfl⟩
  | true =>
    simp only [pass,Bool.not_true,Bool.false_eq_true,if_false] at h
    obtain ⟨_,_,u⟩ := (FileFlow.bind_ok ..).mp h
    obtain ⟨d,_,e⟩ := (FileFlow.bind_ok ..).mp u
    by_cases zero : d.assigned = 0
    · rw [if_pos zero] at e; cases e; exact ⟨rfl,rfl⟩
    rw [if_neg zero] at e
    have eq := finding _ _ _ _ e
    change b.finding = found at eq
    rw [eq,pass] at bad
    contradiction

variable (price : Denominated P I) (cut : Moment)

theorem noneAccepted (ok : price.grant cut = .ok none) : price.chain.transfersAt cut = .ok [] := by
  unfold Denominated.grant at ok
  obtain ⟨ss,h,e⟩ := (FileFlow.bind_ok ..).mp ok
  cases ss with
  | nil => exact h
  | cons x xs =>
    simp only [List.head?] at e
    obtain ⟨_,_,u⟩ := (FileFlow.bind_ok ..).mp e
    simp [pure,Except.pure] at u

theorem initial (no : price.chain.subsequent = []) (ok : price.grant cut = .ok none)
    (late : cut.before (stamp price) = false) :
    ∃ b, (before price (stamp price)).atTime (stamp price) = .ok b ∧ b.account.byIdentity = 0 := by
  have h := noneAccepted price cut ok
  unfold Series.transfersAt at h
  obtain ⟨b,read,e⟩ := (FileFlow.bind_ok ..).mp h
  have eq : StageBound.accepted b.stages = [] := Except.ok.inj e
  unfold Series.lastMoveState at read
  obtain ⟨ps,m,step⟩ := (FileFlow.bind_ok ..).mp read
  have shape := SingleGrant.one price.chain no cut ps m
  unfold stamp at late
  rw [late,if_neg Bool.false_ne_true] at shape
  rw [shape] at step
  have state : (before price (stamp price)).atTime (stamp price) = .ok b := step
  obtain ⟨rs,a,_,prior,action⟩ := SplitRun.opening price no b state
  obtain ⟨empty,paid⟩ := SplitRun.replay price.chain _ _ _ prior
  have zero : a.account.byIdentity = 0 := paid.2.2
  change a.stages = [] at empty
  simp only [Series.applyMove,empty,List.isEmpty,if_true] at action
  obtain ⟨u,act,entry⟩ := (FileFlow.bind_ok ..).mp action
  cases entry
  have bad : u.finding.passes = false := by
    cases pass : u.finding.passes <;> simp [StageBound.accepted,pass] at eq ⊢
  exact ⟨_,state,(failed _ _ _ act bad).2.trans zero⟩

end Obligations.Audit.RejectedMove
