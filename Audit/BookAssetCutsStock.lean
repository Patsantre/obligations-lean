import Audit.BookAssetCutsBridge
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookReserve (report)

def guardAt (src : Source) (t : Surety.Moment) (p : Proposal Nat Nat) :=
  (reopen src t stamp last p .ordinary).map fun f => f.claim.quantity

def simultaneous : Source :=
  let s := cash true
  {s with journal := s.journal ++ [⟨200,69,⟨49,1⟩,.receipt ⟨1,2,.money 7,1,.pay 101⟩⟩]}

theorem guarded :
    guardAt (cash true) ⟨46,3⟩ buy = .error .stale ∧
    guardAt (cash false) ⟨46,3⟩ buy = .error .stale ∧
    guardAt (cash true) ⟨47,1⟩ buy = .ok 1 ∧
    guardAt (cash false) ⟨47,1⟩ buy = .ok 0 ∧
    guardAt (stock 1) ⟨2,1⟩ shares = .error .stale ∧
    guardAt (stock 2) ⟨2,1⟩ shares = .ok 8 ∧
    guardAt simultaneous ⟨47,1⟩ buy = .error .collision :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem custody :
    report (stock 1) 4 = .inr (0,2,8,some 0) ∧
    report (stock 2) 4 = .inr (0,10,0,some 8) ∧
    title (stock 1) stamp shares = some (.noExistingBalance,3,0,false) ∧
    title (stock 2) stamp shares = some (.passed,4,8,false) :=
  ⟨BookAsset.shares,BookAsset.otherIssue,oldCut.2.2.2.2.2⟩

def claimFor (a : Asset Nat) (b : Basis) (n : Nat) : DebtAccount Nat Nat :=
  {debt := ⟨4,2,3,a,n,b⟩}

def pool (a : Asset Nat) (b : Basis) (n d : Nat) : State Nat Nat :=
  {fund := BookEarnestCuts.capital n,debts := [(4,claimFor a b d)]}

def transfer (fund debt : Asset Nat) (basis : Basis) (n d m : Nat) :=
  (pool debt basis n d).applyCredit (BookReserve.file fund debt basis 0).terms 4 m

def credit (fund debt : Asset Nat) (basis : Basis) (n d m : Nat) :=
  if eligibleDebt (BookReserve.file fund debt basis 0).terms (claimFor debt basis d).debt then
    min n (min m d) else 0

theorem qualifies (fund debt : Asset Nat) (basis : Basis) (n d m : Nat) :
    0 < credit fund debt basis n d m ↔
      debt = fund ∧ BookAsset.compatible debt basis ∧ 0 < n ∧ 0 < d ∧ 0 < m := by
  unfold credit
  have h := BookAsset.admissible (BookReserve.file fund debt basis 0).terms (claimFor debt basis d).debt
  split
  · rename_i ok
    obtain ⟨_,_,same,good⟩ := h.mp ok
    change debt = fund at same
    change BookAsset.compatible debt basis at good
    simp [same] at good ⊢
    simp [good]
    omega
  · rename_i bad
    have neg : ¬ (debt = fund ∧ BookAsset.compatible debt basis) :=
      fun a => bad (h.mpr ⟨rfl,rfl,a.1,a.2⟩)
    simp only [Nat.lt_irrefl,false_iff]
    exact fun e => neg ⟨e.1,e.2.1⟩

def lookup {K P : Type} [DecidableEq K] (s : State K P) (k : K) := s.debts.lookup k

theorem ledger (fund debt : Asset Nat) (basis : Basis) (n d m : Nat) :
    let s := transfer fund debt basis n d m
    let x := credit fund debt basis n d m
    s.fund.held = n-x ∧ s.fund.used = x ∧
      (lookup s 4).map DebtAccount.remaining = some (d-x) := by
  have found : (pool debt basis n d).debts.lookup 4 = some (claimFor debt basis d) := by
    simp [pool,List.lookup]
  obtain ⟨q,h,left,_,held,spent,_⟩ := creditBalances (pool debt basis n d)
    (BookReserve.file fund debt basis 0).terms 4 m (claimFor debt basis d) found rfl (Nat.le_refl 0)
  have e : (claimFor debt basis d).remaining = d := by change d-0 = d; rfl
  rw [e] at left held spent
  change q.remaining + credit fund debt basis n d m = d at left
  change (transfer fund debt basis n d m).fund.held + credit fund debt basis n d m = n at held
  change (transfer fund debt basis n d m).fund.used = 0 + credit fund debt basis n d m at spent
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  have l : lookup (transfer fund debt basis n d m) 4 = some q := h
  rw [l]
  change some q.remaining = _
  exact congrArg some (by omega)

end Obligations.Audit.BookAssetCuts
