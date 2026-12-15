import Audit.BookAssetCutsCosts
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false


def feesAt (first : Bool) (old next : Nat) :=
  let f := exampleFile first .ordinary
  let c : Costs Nat Nat := {expenses true false false 1 with fromOldAtOpening := old,fromNewAtOpening := next}
  (c.atTime f last).map
    fun b => (b.solidary.remaining,b.excess)

theorem feeBalance (first : Bool) (old next : Nat) :
    feesAt first old next = .ok (if first then (60-(old+next),old+next-60) else (0,0)) := by
  cases first
  · rfl
  · change feesAt true old next = .ok (60-(old+next),old+next-60)
    rw [← (report old next).1]
    rfl

theorem indistinguishable (old next : Nat) :
    ((feesAt true old next).map Prod.fst = (feesAt false old next).map Prod.fst ↔ 60 ≤ old+next) ∧
    (feesAt true old next = feesAt false old next ↔ old+next = 60) := by
  rw [feeBalance,feeBalance]
  simp [Except.map]
  omega

def saved (first : Bool) := reopen (cash first) ⟨47,1⟩ stamp last buy .ordinary

theorem opened (first : Bool) : saved first = .ok (exampleFile first .ordinary) := by
  cases first <;> rfl

theorem crossed (first : Bool) :
    ∃ s a, (cash first).atTime stamp = .ok s ∧
      lookup s 101 = some a ∧ a.remaining = (if first then 1 else 0) ∧
      (exampleFile first .ordinary).claim.duty 2 (if first then 1 else 0)
        SecurityPayment.Delivery.mk = a.claim := by
  obtain ⟨_,s,a,_,_,read,key,eq,duty⟩ :=
    reconciled (cash first) ⟨47,1⟩ stamp last buy .ordinary _ (opened first)
  have q : (exampleFile first .ordinary).claim.quantity = (if first then 1 else 0) := by
    cases first <;> rfl
  have c : (exampleFile first .ordinary).claim.creditor = 2 := by cases first <;> rfl
  rw [c,q] at duty
  rw [eq] at q
  exact ⟨s,a,read,key,q,duty⟩

theorem kept (first : Bool) :
    let f := exampleFile first .otherInseparable
    (f.move (ClaimTransfer.Account.opening f.claim)).map (fun s => (s.holder,s.remaining,s.finding)) =
      .ok (2,if first then 1 else 0,if first then .personal else .noExistingBalance) := by
  dsimp only
  rw [personal _ _ (by cases first <;> decide)]
  cases first <;> rfl

end Obligations.Audit.BookAssetCuts
