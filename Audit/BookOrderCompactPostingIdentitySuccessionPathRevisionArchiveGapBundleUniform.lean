import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleUnits
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle

variable (seen : Moment) (ch : ClaimTransfer.Character)
theorem amountIndependent (p : ClaimTransfer.Proposal String P) (t : ClaimTransfer.Terms)
    (x y : Portion) (a : x.lo < x.hi) (b : y.lo < y.hi) :
    p.atTime (claim ch p x) t p.move.effective =
    p.atTime (claim ch p y) t p.move.effective := by
  have u : x.hi-x.lo ≠ 0 := by omega
  have v : y.hi-y.lo ≠ 0 := by omega
  simp only [ClaimTransfer.Proposal.atTime,claim,u,v,if_false]

theorem sameDecision (d : Deed P) (x y : Portion) (a : x.lo < x.hi) (b : y.lo < y.hi)
    (s : Step P) (p : proven seen ch (place x d) s) :
    proven seen ch (place y d) {s with part := y} := by
  cases d with
  | assign k proposal t =>
    obtain ⟨h,n,f,u,w,rfl⟩ := p
    rw [amountIndependent ch _ _ _ _ a b] at u
    exact ⟨h,n,f,u,w,rfl⟩
  | assume =>
    obtain ⟨f,h,e,t,u,v,rfl⟩ := p
    exact ⟨f,h,e,t,u,v,rfl⟩
  | substitute =>
    obtain ⟨k,f,h,e,m,t,u,v,rfl⟩ := p
    exact ⟨k,f,h,e,m,t,u,v,rfl⟩
  | jointSale j =>
    simp only [place,proven,JointSale.justified,JointSale.title] at p ⊢
    obtain ⟨h,u,v,rfl⟩ := p
    rw [amountIndependent ch _ _ _ _ a b] at u v
    exact ⟨h,u,v,rfl⟩

theorem uniform (d : Deed P) (xs : List Portion) (h : canonicalSet xs)
    (x y : Portion) (u : x ∈ xs) (v : y ∈ xs)
    (s t : Step P) (p : proven seen ch (place x d) s) (q : proven seen ch (place y d) t) :
    t = {s with part := y} := by
  obtain ⟨n,f,rfl⟩ := h
  obtain ⟨j,_,_,rfl⟩ := (Distribution.cell_mem ..).mp u
  obtain ⟨i,_,_,rfl⟩ := (Distribution.cell_mem ..).mp v
  have g := sameDecision seen ch d ⟨j,j+1⟩ ⟨i,i+1⟩ (Nat.lt_succ_self _) (Nat.lt_succ_self _) s p
  exact Except.ok.inj (((read_exact ..).mpr q).symm.trans ((read_exact ..).mpr g))

end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
