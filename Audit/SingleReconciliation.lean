import Audit.SinglePeaks

namespace Obligations.Audit.SingleReconciliation
open ClaimTransfer PriceMaxima SinglePeaks ChainSlices SnapshotBook
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment) (g : GrantedPart)
variable (a : LedgerGrid.State price.chain)

theorem shares (no : price.chain.subsequent = []) (ok : price.grant cut = .ok (some g))
    (xs : List PricePoint) (obs : price.observations cut (some g) = .ok xs)
    (actual : price.chain.atTime cut = .ok a) :
    holder cut xs g.part = a.account.holderBalance ∧
    retained cut xs g.part price.chain.base.claim.quantity = a.account.retained ∧
    ChainBalance.amount cut (some g) xs = a.account.discharged := by
  obtain ⟨b,init⟩ := FirstAccount.describe price cut g no ok
  have lt := init.late
  rw [init.date] at lt
  have run := SplitRun.afterMove price no b init.read cut a lt actual
  have upper := upperBounds price cut g xs b a no init obs run
  have lower := lowerBounds price cut g xs b a no init obs run
  obtain ⟨rs,_,last⟩ := run
  obtain ⟨h,k,id⟩ := (SplitRun.replay price.chain _ b a last).2
  have share := init.share
  have seller := init.seller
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

theorem whole (no : price.chain.subsequent = []) (d : Discharge.Duty String P)
    (ok : price.snapshot cut = .ok (some g,d)) (actual : price.chain.atTime cut = .ok a)
    (n : Nat) (read : (book d).remaining d.target cut cut = .ok n) :
    n = a.account.remaining := by
  obtain ⟨xs,obs,bal⟩ := balance price cut _ d ok n read
  have parts := shares price cut g a no (price.snapshot_trace cut _ _ ok).1 xs obs actual
  rw [parts.2.2] at bal
  exact Nat.add_right_cancel (bal.trans a.account.balanced.symm)

theorem slices (no : price.chain.subsequent = []) (d : Discharge.Duty String P)
    (ok : price.snapshot cut = .ok (some g,d)) (actual : price.chain.atTime cut = .ok a)
    (n pre buyer seller : Nat)
    (all : (book d).remaining d.target cut cut = .ok n)
    (early : (book d).remaining d.target cut cut (.part ⟨0,g.part.lo⟩) = .ok pre)
    (sold : (book d).remaining d.target cut cut (.part g.part) = .ok buyer)
    (own : (book d).remaining d.target cut cut (.part ⟨g.part.hi,price.chain.base.claim.quantity⟩) = .ok seller) :
    pre = 0 ∧ buyer = a.account.holderBalance ∧ seller = a.account.retained ∧
    n = a.account.remaining ∧ n = buyer + seller := by
  obtain ⟨grant,xs,obs,_⟩ := price.snapshot_trace cut _ d ok
  obtain ⟨left,right,_⟩ := shares price cut g a no grant xs obs actual
  obtain ⟨z,u,v,sum⟩ := ChainSlices.read cut xs price g d ok obs n pre buyer seller all early sold own
  exact ⟨z,u.trans left,v.trans right,whole price cut g a no d ok actual n all,sum⟩

end Obligations.Audit.SingleReconciliation
