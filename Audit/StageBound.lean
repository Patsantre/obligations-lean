import Audit.AccountFlow
import Obligations.SuccessiveNotice

namespace Obligations.Audit.StageBound
open ClaimTransfer AccountFlow
variable {K P I : Type} {n : Nat}

def accepted (ss : List (Stage K P)) := ss.filter (fun t => t.finding.passes)

def Bound (s : ChainState K P n) :=
  match accepted s.stages with
  | [] => s.stages = [] → s.account.byIdentity = 0
  | t :: ts => t.quantity ≤ n ∧ s.account.holderBalance + s.account.byIdentity ≤ t.quantity ∧
      ∀ u ∈ t :: ts, u.byIdentity ≤ s.account.byIdentity

theorem payment (s b : ChainState K P n) (ok : Bound s)
    (stages : b.stages = s.stages) (paid : Paid s.account b.account) : Bound b := by
  unfold Bound at *
  rw [stages,paid.2.2]
  cases h : accepted s.stages <;> simp only [h] at ok ⊢
  · exact ok
  exact ⟨ok.1,Nat.le_trans (Nat.add_le_add_right paid.1 _) ok.2.1,ok.2.2⟩

theorem acquisition [DecidableEq P] (a b : Account K P n) (debtor : P) (rule : IdentityRule)
    (ok : a.afterAcquisition debtor rule = .ok b) :
    b.holderBalance + b.byIdentity = a.holderBalance + a.byIdentity ∧ a.byIdentity ≤ b.byIdentity := by
  simp only [Account.afterAcquisition,pure,Except.pure] at ok
  split at ok
  · cases ok; simp
  cases rule <;> first | contradiction | cases ok <;> simp [Account.holderBalance] <;> omega

theorem first (s b : ChainState K P n) (p : Proposal K P) (prior : Bound s) (empty : s.stages = [])
    (posted : b.stages = [⟨p,b.account.finding,
       if b.account.finding.passes then b.account.holderBalance + (b.account.byIdentity-s.account.byIdentity) else 0,
       b.account.byIdentity-s.account.byIdentity⟩]) : Bound b := by
  have zero : s.account.byIdentity = 0 := by simpa [Bound,empty,accepted] using prior
  cases h : b.account.finding.passes with
  | false => simp [Bound,accepted,posted,h]
  | true =>
    have le := b.account.identityWithin
    have bal := b.account.balanced
    simp [Bound,accepted,posted,h,zero,Account.holderBalance]
    omega

private theorem filterAdd (xs ys : List (Stage K P)) :
    accepted (xs ++ ys) = accepted xs ++ accepted ys := by
  unfold accepted
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : x.finding.passes <;> simp [List.filter,h,ih]

private theorem member (xs ys : List α) (u : α) : u ∈ xs ++ ys ↔ u ∈ xs ∨ u ∈ ys := by
  induction xs <;> simp_all [or_assoc]

theorem later (s b : ChainState K P n) (p : Stage K P) (prior : Bound s)
    (existsStage : s.stages.any (fun t => t.finding.passes) = true)
    (posted : b.stages = s.stages ++ [p])
    (cap : b.account.holderBalance + b.account.byIdentity = s.account.holderBalance + s.account.byIdentity)
    (inc : s.account.byIdentity ≤ b.account.byIdentity)
    (amount : p.byIdentity ≤ b.account.byIdentity) : Bound b := by
  have nonempty : accepted s.stages ≠ [] := by
    obtain ⟨x,m,h⟩ := List.any_eq_true.mp existsStage
    have a : x ∈ accepted s.stages := List.mem_filter.mpr ⟨m,h⟩
    intro eq
    rw [eq] at a
    contradiction
  unfold Bound at prior ⊢
  have app : accepted b.stages = accepted s.stages ++ accepted [p] := by
    rw [posted,filterAdd]
  rw [app]
  cases h : accepted s.stages with
  | nil => contradiction
  | cons t ts =>
    rw [h] at prior
    refine ⟨prior.1,cap.symm ▸ prior.2.1,?_⟩
    intro u m
    rcases (member (t :: ts) (accepted [p]) u).mp m with old | new
    · exact Nat.le_trans (prior.2.2 _ old) inc
    have eq := (List.mem_filter.mp new).1
    simp at eq
    exact eq.symm ▸ amount

end Obligations.Audit.StageBound
