import Audit.RunInvariant

namespace Obligations.Audit.ChainFlow
open ClaimTransfer LedgerGrid FileFlow SeriesOpening
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (c : Series String P I)

def total (s : State c) := s.account.holderBalance + s.account.byIdentity

theorem next (s b : State c) (p : NextTransfer String P) (h : s.stages ≠ [])
    (ok : c.applyMove s p = .ok b) :
    b.stages ≠ [] ∧ b.account.retained = s.account.retained ∧ total c b = total c s ∧
      s.account.byIdentity ≤ b.account.byIdentity := by
  have ne : s.stages.isEmpty = false := by cases e : s.stages <;> simp_all [List.isEmpty]
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure,ne,Bool.false_eq_true,if_false] at ok
  split at ok
  all_goals
    repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨finding,_,u⟩ := (bind_ok ..).mp ok
    split at u
    · cases u; exact ⟨by simp,rfl,rfl,Nat.le_refl _⟩
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp u
    split at e
    · cases e; exact ⟨by simp,rfl,rfl,Nat.le_refl _⟩
    obtain ⟨a,act,eq⟩ := (bind_ok ..).mp e
    cases eq
    have cap := StageBound.acquisition _ _ _ _ act
    have ret := (IdentityFlow.acquisition _ _ _ _ act).1
    exact ⟨by simp,ret,cap⟩

def Progress (s b : State c) := b.stages ≠ [] ∧ b.account.retained ≤ s.account.retained ∧
  total c b ≤ total c s ∧ s.account.byIdentity ≤ b.account.byIdentity

theorem invariant (s : State c) : RunInvariant.Invariant c (Progress c s) := by
  constructor
  · intro a b p prior ok
    obtain ⟨ne,r,t,i⟩ := next c a b p prior.1 ok
    exact ⟨ne,r ▸ prior.2.1,t ▸ prior.2.2.1,Nat.le_trans prior.2.2.2 i⟩
  intro a b prior stages paid
  unfold Progress total at *
  rw [stages,paid.2.2]
  exact ⟨prior.1,Nat.le_trans paid.2.1 prior.2.1,
    Nat.le_trans (Nat.add_le_add_right paid.1 _) prior.2.2.1,prior.2.2.2⟩

theorem resume (ps : List (NextTransfer String P)) (rs : List (Row String P I))
    (s b : State c) (h : s.stages ≠ []) (ok : resumeFrom c ps rs s = .ok b) :
    Progress c s b :=
  RunInvariant.resume c (invariant c s) ps rs s b ⟨h,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩ ok

end Obligations.Audit.ChainFlow
