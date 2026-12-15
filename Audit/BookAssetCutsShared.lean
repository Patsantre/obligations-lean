import Audit.BookAssetCutsObserve
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false
open PersonalLiquidationConsistency (Sequence)
variable (part objected intact yes : Bool) (seq : Sequence)
variable (first : Bool) (old next due excess : Nat)

def safe :=
  guardAt (cash first) ⟨46,3⟩ buy = .error .stale ∧
  (∃ s a, (cash first).atTime stamp = .ok s ∧ lookup s 101 = some a ∧
    a.remaining = (if first then 1 else 0) ∧
    (exampleFile first .ordinary).claim.duty 2 (if first then 1 else 0)
      SecurityPayment.Delivery.mk = a.claim) ∧
  title (cash first) stamp buy = some
    (if first then .passed else .noExistingBalance,if first then 4 else 2,if first then 1 else 0,true) ∧
  (let f := exampleFile first .otherInseparable
   (f.move (ClaimTransfer.Account.opening f.claim)).map (fun s => (s.holder,s.remaining,s.finding)) =
     .ok (2,if first then 1 else 0,if first then .personal else .noExistingBalance))

theorem valid : safe first := by
  refine ⟨?_,crossed first,?_,kept first⟩
  · cases first
    · exact guarded.2.1
    · exact guarded.1
  · cases first
    · exact oldCut.2.2.2.1
    · exact oldCut.2.1

def shared :=
  BookEarnestCuts.shared part objected intact yes seq true first
    (if first then 0 else 1) (if first then 1 else 0) ∧ safe first ∧
    feesAt first old next = .ok (due,excess)

def matchesFee :=
  decide (if first then due + old + next = 60 + excess ∧ min due excess = 0
    else due = 0 ∧ excess = 0)

local notation "At" => BookAssetCuts.shared part objected intact yes seq

theorem decision105 :
    matchesFee first old next due excess = true ↔ At first old next due excess := by
  have w := BookEarnestCuts.examples105 part objected intact yes seq
  rw [shared,and_iff_right (valid first),feeBalance,matchesFee,decide_eq_true_eq]
  cases first
  · simp [w.2.1,eq_comm]
  · simp [w.1]
    omega

theorem overlap105 :
    (At true old next due excess ∧ At false old next due excess) ↔
      old+next = 60 ∧ due = 0 ∧ excess = 0 := by
  simp only [← decision105,matchesFee,decide_eq_true_eq]
  simp
  omega

theorem alternative105 (h : At true old next due excess) :
    (due = (vector (BookCosts.net details) old next).1 ∧
      (due,excess) ≠ vector (BookCosts.net details) old next) ↔ 60 ≤ old+next := by
  have e := h.2.2
  rw [feeBalance] at e
  have eq : vector (BookCosts.rises details) old next = (due,excess) :=
    (report old next).1.trans (Except.ok.inj e)
  have m := mask details old next
  rw [eq] at m
  exact m.trans ⟨fun v => v.2.2, fun v => ⟨by decide,by decide,v⟩⟩

end Obligations.Audit.BookAssetCuts
