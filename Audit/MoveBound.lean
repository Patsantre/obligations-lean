import Audit.StageBound
import Audit.FileFlow

namespace Obligations.Audit.MoveBound
open ClaimTransfer StageBound FileFlow
variable {K P I : Type} [DecidableEq K] [DecidableEq P]
variable (c : Series K P I) (s b : ChainState K P c.base.claim.quantity)

set_option maxHeartbeats 1000000

theorem move (p : NextTransfer K P) (prior : Bound s) (ok : c.applyMove s p = .ok b) :
    Bound b := by
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure] at ok
  split at ok
  · rename_i h
    obtain ⟨_,_,e⟩ := (bind_ok ..).mp ok
    cases e
    have empty : s.stages = [] := by cases eq : s.stages <;> simp [eq,List.isEmpty] at h ⊢
    exact StageBound.first s _ p.proposal prior empty rfl
  have more (valid : s.stages.any (fun x => x.finding.passes) = true)
      (finding : Finding) (qty : Nat) (a : Account K P c.base.claim.quantity)
      (cap : a.holderBalance + a.byIdentity = s.account.holderBalance + s.account.byIdentity)
      (inc : s.account.byIdentity ≤ a.byIdentity)
      (people : List P) :
      Bound {s with account := a,stages := s.stages ++
        [⟨p.proposal,finding,qty,a.byIdentity-s.account.byIdentity⟩],protectedFormer := people} :=
    later s _ _ prior valid rfl cap inc (Nat.sub_le _ _)
  split at ok
  all_goals
    repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨finding,_,h⟩ := (bind_ok ..).mp ok
    split at h
    · cases h
      refine later s _ _ prior ?_ rfl rfl (Nat.le_refl _) (Nat.zero_le _)
      simp_all
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp h
    split at e
    · cases e
      refine later s _ _ prior ?_ rfl rfl (Nat.le_refl _) (Nat.zero_le _)
      simp_all
    obtain ⟨a,step,eq⟩ := (bind_ok ..).mp e
    cases eq
    have rule := acquisition _ _ _ _ step
    refine more ?_ finding d.assigned a rule.1 rule.2 _
    simp_all

end Obligations.Audit.MoveBound
