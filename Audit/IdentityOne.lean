import Audit.RunInvariant

namespace Obligations.Audit.IdentityOne
open ClaimTransfer LedgerGrid FileFlow SeriesOpening
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I] {n : Nat}

def count (xs : List (Stage String P)) :=
  ((xs.filter (·.finding.passes)).filter (fun x => decide (0 < x.byIdentity))).length

def Bound (s : ChainState String P n) :=
  IdentityFlow.exactStage s ∧ count s.stages ≤ if s.account.byIdentity = 0 then 0 else 1

theorem payment (s b : ChainState String P n) (prior : Bound s)
    (stages : b.stages = s.stages) (paid : AccountFlow.Paid s.account b.account) :
    Bound b := by
  refine ⟨IdentityFlow.payment s b prior.1 stages paid,?_⟩
  rw [stages,paid.2.2]
  exact prior.2

private theorem append (xs : List (Stage String P)) (x : Stage String P) :
    count (xs ++ [x]) = count xs + count [x] := by
  have join (ys zs : List (Stage String P)) (f : Stage String P → Bool) :
      (ys ++ zs).filter f = ys.filter f ++ zs.filter f := by
    induction ys with
    | nil => rfl
    | cons y ys ih => cases h : f y <;> simp [List.filter,h,ih]
  simp [count,join,List.length_append]

private theorem later (s b : ChainState String P n) (prior : Bound s) (x : Stage String P)
    (stages : b.stages = s.stages ++ [x])
    (cap : b.account.holderBalance + b.account.byIdentity =
      s.account.holderBalance + s.account.byIdentity)
    (mono : s.account.byIdentity ≤ b.account.byIdentity)
    (amount : x.byIdentity = b.account.byIdentity - s.account.byIdentity) :
    count b.stages ≤ if b.account.byIdentity = 0 then 0 else 1 := by
  rw [stages,append]
  have pre := prior.2
  have zero : s.account.byIdentity = 0 ∨ s.account.holderBalance = 0 := prior.1.imp_right And.left
  cases h : x.finding.passes <;> by_cases pos : 0 < x.byIdentity <;>
    simp [count,List.filter,h,pos] at pre ⊢ <;> split at pre <;> split <;> omega

set_option maxHeartbeats 1500000 in
theorem moveStep (c : Series String P I) (s b : State c) (p : NextTransfer String P) (prior : Bound s)
    (ok : c.applyMove s p = .ok b) : Bound b := by
  refine ⟨IdentityFlow.moveStep c s b p prior.1 ok,?_⟩
  simp only [Series.applyMove,ok_bind,err_bind,pure,Except.pure] at ok
  split at ok
  · obtain ⟨u,_,e⟩ := (bind_ok ..).mp ok
    cases e
    cases h : u.finding.passes <;> by_cases z : u.byIdentity = 0 <;>
      simp [count,List.filter,h,z] <;> split <;> simp
  split at ok
  all_goals repeat' first | split at ok | contradiction
  all_goals
    obtain ⟨finding,_,h⟩ := (bind_ok ..).mp ok
    split at h
    · cases h; exact later s _ prior _ rfl rfl (Nat.le_refl _) (Nat.sub_self _).symm
    obtain ⟨d,_,e⟩ := (bind_ok ..).mp h
    split at e
    · cases e; exact later s _ prior _ rfl rfl (Nat.le_refl _) (Nat.sub_self _).symm
    obtain ⟨a,act,eq⟩ := (bind_ok ..).mp e
    cases eq
    exact later s _ prior _ rfl (StageBound.acquisition _ _ _ _ act).1 (StageBound.acquisition _ _ _ _ act).2 rfl

theorem state (c : Series String P I) (t : Moment) (b : State c) (ok : c.atTime t = .ok b) :
    Bound b := by
  rw [eq_compute] at ok
  unfold compute at ok
  obtain ⟨ps,_,h⟩ := (bind_ok ..).mp ok
  obtain ⟨rs,_,h⟩ := (bind_ok ..).mp h
  exact RunInvariant.resume (c := c) (prop := Bound)
    ⟨moveStep c,payment⟩ ps rs (start c) b ⟨Or.inl rfl,Nat.zero_le _⟩ h

theorem single (c : Series String P I) (cut : Moment) (xs : List (Stage String P))
    (ok : c.transfersAt cut = .ok xs) :
    (xs.filter (fun x => decide (0 < x.byIdentity))).length ≤ 1 := by
  obtain ⟨s,h,eq⟩ := (bind_ok ..).mp ok
  cases eq
  have invariant : Bound s := by
    unfold Series.lastMoveState at h
    obtain ⟨moves,_,last⟩ := (bind_ok ..).mp h
    split at last
    · rename_i x _
      let stamp := x.proposal.move.effective
      let atMove := {c with base := {c.base with payments := c.base.payments.filter (fun r => r.time.before stamp)}}
      exact state atMove stamp s last
    cases last
    exact ⟨Or.inl rfl,Nat.zero_le _⟩
  exact Nat.le_trans invariant.2 (by split <;> decide)

end Obligations.Audit.IdentityOne
