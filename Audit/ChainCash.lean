import Audit.ChainReconciliation

namespace Obligations.Audit.ChainCash
open ClaimTransfer SeriesOpening LedgerGrid FileFlow
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

theorem unchanged (s b : State c) (p : NextTransfer String P) (ok : c.applyMove s p = .ok b) :
    b.account.byPerformance = s.account.byPerformance := by
  by_cases empty : s.stages = []
  · simp only [Series.applyMove,empty,List.isEmpty,if_true] at ok
    obtain ⟨_,act,e⟩ := (bind_ok ..).mp ok
    cases e
    exact PaidBefore.transfer _ _ _ act
  obtain ⟨_,r,t,_⟩ := ChainFlow.next c s b p empty ok
  have bal := s.account.balanced
  have bal' := b.account.balanced
  have room := s.account.withinRemaining
  have room' := b.account.withinRemaining
  unfold ChainFlow.total Account.holderBalance at t
  unfold Account.byPerformance
  omega

theorem onlyMoves (ps : List (NextTransfer String P)) (s b : State c)
    (ok : resumeFrom c ps [] s = .ok b) : b.account.byPerformance = s.account.byPerformance := by
  induction ps generalizing s with
  | nil => cases ok; rfl
  | cons p ps ih =>
    rw [Timeline.factor c p ps [] s (by simp)] at ok
    obtain ⟨a,step,run⟩ := (bind_ok ..).mp ok
    exact (ih a run).trans (unchanged c s a p step)

def holds (s b : State c) := IdentityFlow.exactStage b ∧ s.account.discharged ≤ b.account.discharged

theorem invariant (s : State c) : RunInvariant.Invariant c (holds c s) := by
  constructor
  · intro a b p prior ok
    refine ⟨IdentityFlow.moveStep c a b p prior.1 ok,Nat.le_trans prior.2 ?_⟩
    have same := unchanged c a b p ok
    have le : a.account.byIdentity ≤ b.account.byIdentity := by
      by_cases empty : a.stages = []
      · have valid := prior.1
        simp [IdentityFlow.exactStage,empty] at valid
        simp [valid]
      exact (ChainFlow.next c a b p empty ok).2.2.2
    have within := a.account.identityWithin
    have within' := b.account.identityWithin
    unfold Account.byPerformance at same
    omega
  intro a b prior stages paid
  exact ⟨IdentityFlow.payment a b prior.1 stages paid,Nat.le_trans prior.2 (AccountFlow.discharged paid)⟩

theorem monotone (t cut : Moment) (s b : State c) (le : cut.before t = false)
    (short : c.atTime t = .ok s) (long : c.atTime cut = .ok b) :
    s.account.discharged ≤ b.account.discharged := by
  obtain ⟨ps,rs,run,_⟩ := ChainWindow.continueAt c t cut s b le short long
  exact (RunInvariant.resume c (invariant c s) ps rs s b
    ⟨RunInvariant.identity c t s short,Nat.le_refl _⟩ run).2

end Obligations.Audit.ChainCash
