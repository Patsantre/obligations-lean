import Audit.ChainPeaks

namespace Obligations.Audit.ChainReconciliation
open ClaimTransfer PriceMaxima SinglePeaks ChainSlices SnapshotBook
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart)
variable (a : LedgerGrid.State price.chain)

theorem shares (ok : price.grant cut = .ok (some g))
    (xs : List PricePoint) (obs : price.observations cut (some g) = .ok xs)
    (actual : price.chain.atTime cut = .ok a) :
    holder cut xs g.part = a.account.holderBalance ∧
    retained cut xs g.part price.chain.base.claim.quantity = a.account.retained ∧
    ChainBalance.amount cut (some g) xs = a.account.discharged := by
  obtain ⟨_,h,k,_⟩ := ChainStart.limits price cut g a ok actual
  unfold ChainFlow.total at h
  have upper := ChainPeaks.upperBounds price cut g xs a ok obs actual
  have lower := ChainPeaks.lowerBounds price cut g xs a ok obs actual
  have id := (ChainIdentity.amount price cut g xs a ok obs actual).1
  have paid := PriorPeak.exact price cut g ok xs obs
  have bounds := ChainBalance.bounds price cut g ok xs obs
  have bal := a.account.balanced
  have within := a.account.withinRemaining
  have eq : a.account.holderBalance + a.account.retained = a.account.remaining := by
    unfold Account.holderBalance; omega
  unfold PriceBalance.fits at bounds
  unfold held kept at upper lower
  simp only [holder,retained,ChainBalance.amount,PriceBalance.total]
  exact ⟨by omega,by omega,by omega⟩

theorem whole (d : Discharge.Duty String P)
    (ok : price.snapshot cut = .ok (some g,d)) (actual : price.chain.atTime cut = .ok a)
    (n : Nat) (read : (book d).remaining d.target cut cut = .ok n) :
    n = a.account.remaining := by
  obtain ⟨xs,obs,bal⟩ := balance price cut _ d ok n read
  have parts := shares price cut g a (price.snapshot_trace cut _ _ ok).1 xs obs actual
  rw [parts.2.2] at bal
  exact Nat.add_right_cancel (bal.trans a.account.balanced.symm)

theorem slices (d : Discharge.Duty String P)
    (ok : price.snapshot cut = .ok (some g,d)) (actual : price.chain.atTime cut = .ok a)
    (n pre buyer seller : Nat)
    (all : (book d).remaining d.target cut cut = .ok n)
    (early : (book d).remaining d.target cut cut (.part ⟨0,g.part.lo⟩) = .ok pre)
    (sold : (book d).remaining d.target cut cut (.part g.part) = .ok buyer)
    (own : (book d).remaining d.target cut cut (.part ⟨g.part.hi,price.chain.base.claim.quantity⟩) = .ok seller) :
    pre = 0 ∧ buyer = a.account.holderBalance ∧ seller = a.account.retained ∧
    n = a.account.remaining ∧ n = buyer + seller := by
  obtain ⟨grant,xs,obs,_⟩ := price.snapshot_trace cut _ d ok
  obtain ⟨left,right,_⟩ := shares price cut g a grant xs obs actual
  obtain ⟨z,u,v,sum⟩ := ChainSlices.read cut xs price g d ok obs n pre buyer seller all early sold own
  exact ⟨z,u.trans left,v.trans right,whole price cut g a d ok actual n all,sum⟩

end Obligations.Audit.ChainReconciliation
