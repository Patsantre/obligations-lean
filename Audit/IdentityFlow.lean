import Audit.RejectedMove

namespace Obligations.Audit.IdentityFlow
open ClaimTransfer LedgerGrid FileFlow
variable {P I : Type} [DecidableEq P] [DecidableEq I] {n : Nat}

def exactStage (s : ChainState String P n) :=
  s.account.byIdentity = 0 ∨ (s.account.holderBalance = 0 ∧
    ∃ x ∈ s.stages, x.finding.passes = true ∧ x.byIdentity = s.account.byIdentity)

theorem payment (s b : ChainState String P n) (prior : exactStage s)
    (stages : b.stages = s.stages) (paid : AccountFlow.Paid s.account b.account) :
    exactStage b := by
  unfold exactStage
  rw [stages,paid.2.2]
  rcases prior with z | ⟨empty,x⟩
  · exact Or.inl z
  exact Or.inr ⟨Nat.eq_zero_of_le_zero (Nat.le_trans paid.1 (Nat.le_of_eq empty)),x⟩

theorem acquisition (a b : Account String P n) (debtor : P) (rule : IdentityRule)
    (ok : a.afterAcquisition debtor rule = .ok b) :
    b.retained = a.retained ∧ (b.byIdentity = a.byIdentity ∨
      (b.holderBalance = 0 ∧ b.byIdentity = a.byIdentity + a.holderBalance)) := by
  simp only [Account.afterAcquisition,pure,Except.pure] at ok
  split at ok
  · cases ok; simp
  cases rule <;> first | contradiction | cases ok <;> simp [Account.holderBalance]

theorem initial (f : File String P I) (a b : Account String P f.claim.quantity)
    (ok : f.move a = .ok b) (zero : a.byIdentity = 0) :
    b.byIdentity = 0 ∨ b.holderBalance = 0 ∧ b.finding.passes = true := by
  simp only [File.move,pure,Except.pure,ok_bind] at ok
  obtain ⟨found,_,h⟩ := (bind_ok ..).mp ok
  cases pass : found.passes with
  | false =>
    simp only [pass,Bool.not_false,if_true] at h
    cases h
    exact Or.inl zero
  | true =>
    simp only [pass,Bool.not_true,Bool.false_eq_true,if_false] at h
    obtain ⟨_,_,u⟩ := (bind_ok ..).mp h
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp u
    by_cases none : d.assigned = 0
    · rw [if_pos none] at e; cases e; exact Or.inl zero
    rw [if_neg none] at e
    rcases (acquisition _ _ _ _ e).2 with eq | ⟨empty,_⟩
    · exact Or.inl (eq.trans zero)
    exact Or.inr ⟨empty,by rw [RejectedMove.finding _ _ _ _ e]; exact pass⟩

theorem append (s b : ChainState String P n) (prior : exactStage s) (x : Stage String P)
    (stages : b.stages = s.stages ++ [x])
    (cap : b.account.holderBalance + b.account.byIdentity =
      s.account.holderBalance + s.account.byIdentity)
    (step : b.account.byIdentity = s.account.byIdentity ∨
      (b.account.holderBalance = 0 ∧ x.finding.passes = true ∧
       x.byIdentity = b.account.byIdentity - s.account.byIdentity)) : exactStage b := by
  by_cases same : b.account.byIdentity = s.account.byIdentity
  · rcases prior with z | ⟨empty,y,m,passed,amt⟩
    · exact Or.inl (same.trans z)
    refine Or.inr ⟨by omega,y,?_,passed,amt.trans same.symm⟩
    rw [stages]
    exact List.mem_append_of_mem_left _ m
  obtain ⟨empty,passed,amt⟩ := step.resolve_left same
  have zero : s.account.byIdentity = 0 := by
    rcases prior with h | ⟨h,_⟩
    · exact h
    omega
  refine Or.inr ⟨empty,x,?_,passed,by omega⟩
  rw [stages]
  exact List.mem_append_of_mem_right _ (.head _)

variable (c : Series String P I) (s b : State c)

set_option maxHeartbeats 1000000

theorem moveStep (p : NextTransfer String P) (prior : exactStage s)
    (ok : c.applyMove s p = .ok b) : exactStage b := by
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure] at ok
  split at ok
  · rename_i h
    obtain ⟨u,act,e⟩ := (bind_ok ..).mp ok
    cases e
    have empty : s.stages = [] := by cases eq : s.stages <;> simp [eq,List.isEmpty] at h ⊢
    have zero : s.account.byIdentity = 0 := by simpa [exactStage,empty] using prior
    rcases initial c.base s.account u act zero with z | ⟨a,yes⟩
    · exact Or.inl z
    exact Or.inr ⟨a,_,.head _,yes,by simp [zero]⟩
  split at ok
  all_goals repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨finding,_,h⟩ := (bind_ok ..).mp ok
    split at h
    · cases h; exact append s _ prior _ rfl rfl (Or.inl rfl)
    rename_i pass
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp h
    split at e
    · cases e; exact append s _ prior _ rfl rfl (Or.inl rfl)
    obtain ⟨a,act,eq⟩ := (bind_ok ..).mp e
    cases eq
    have cap := (StageBound.acquisition _ _ _ _ act).1
    refine append s _ prior _ rfl cap ?_
    rcases (acquisition _ _ _ _ act).2 with z | ⟨endBal,_⟩
    · exact Or.inl z
    exact Or.inr ⟨endBal,by simpa using pass,rfl⟩

end Obligations.Audit.IdentityFlow
