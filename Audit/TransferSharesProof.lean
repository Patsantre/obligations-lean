import Audit.TransferSharesChain

namespace Obligations.Audit.TransferShares
open ClaimTransfer Priority TransferPriority TransferRun TransferReplay TransferDelta
open TransferContinuation (Plan Result chain)
open Surety (Moment)
variable {P : Type} [DecidableEq P]
open LedgerGrid (State Cursor move)
variable (k : Case P) (seen : Moment) (g : Title P) (choose : Allocation)
variable (c : LedgerOf P)

theorem ordinary (v : Wire P) (s : State c) (ok : basis k seen g c v s = .ok none) :
    entries k seen v = [] := by
  unfold basis at ok
  dsimp only at ok
  split at ok
  · rename_i h
    have e := (Bool.and_eq_true _ _ |>.mp h).1
    cases u : entries k seen v <;> simp [u,List.isEmpty] at e ⊢
  repeat' first | split at ok | cases ok

theorem authorized (v : Wire P) (s : State c) (n : Nat)
    (ok : basis k seen g c v s = .ok (some n)) :
    entries k seen v ≠ [] ∧ n ≤ (cash v).quantity ∧
    ∃ rs, (race k.contest).atTime v.time seen = .ok ⟨some g,rs⟩ ∧ leads g rs ∧
      ∀ f ∈ entries k seen v, matchesFinding g rs v n f = true := by
  unfold basis at ok
  dsimp only at ok
  split at ok
  · cases ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i order result
  split at ok <;> try contradiction
  rename_i valid
  split at ok <;> try contradiction
  rename_i u finding
  cases ok
  obtain ⟨ne,le,all⟩ := (agree_iff ..).mp finding
  cases order with
  | mk first rs =>
    simp [earlier_iff] at valid
    obtain ⟨rfl,h⟩ := valid
    exact ⟨ne,le,rs,result,h,all⟩

theorem posted (v : Wire P) (s z : State c) (r : EntryResult)
    (ok : post k seen g choose c v s = .ok (z,some r)) :
    entries k seen v ≠ [] ∧ r.id = v.id ∧ r.paid = (cash v).quantity ∧
    r.recognized ≤ r.paid ∧ r.seller + r.buyer = min r.recognized s.account.remaining ∧
    z.account.retained + r.seller = s.account.retained ∧
    z.account.holderBalance + r.buyer = s.account.holderBalance ∧
    z.account.byPerformance = s.account.byPerformance + (r.seller + r.buyer) ∧
    z.account.otherUnapplied + (r.seller + r.buyer) = s.account.otherUnapplied + r.paid ∧
    z.account.assigneeReceipts = s.account.assigneeReceipts ∧
    z.account.byIdentity = s.account.byIdentity ∧
    directed s.account r.recognized v r.seller ∧
    (choose v.id = some r.seller ∨ ∀ y, directed s.account r.recognized v y → y = r.seller) := by
  unfold post at ok
  split at ok
  · contradiction
  · repeat' first | split at ok | cases ok
  rename_i n found
  split at ok <;> try contradiction
  rename_i x selected
  obtain ⟨ne,le,_⟩ := authorized _ _ _ _ _ _ _ found
  obtain ⟨fit,how⟩ := (selectFor_iff ..).mp selected
  have full : x + (used s.account n - x) = used s.account n := by
    obtain ⟨_,_,_,sum⟩ := fit.1
    omega
  obtain ⟨l,h,_,perf,unused,id,_,cashEq,_⟩ := effects _ _ _ _ fit.1 le
  unfold enact at ok
  cases ok
  dsimp only
  rw [full]
  exact ⟨ne,rfl,rfl,le,rfl,l,h,perf,unused,cashEq,id,fit,how.imp_right And.right⟩

theorem normal (v : Wire P) (s z : State c)
    (ok : post k seen g choose c v s = .ok (z,none)) :
    entries k seen v = [] ∧ c.post s v = .ok z := by
  unfold post at ok
  split at ok
  · contradiction
  · rename_i h
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨ordinary _ _ _ _ _ _ h,by assumption⟩
  split at ok <;> cases ok

end Obligations.Audit.TransferShares
