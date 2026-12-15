import Audit.BookAnnexGrounds
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
def balances (g : Ground) (d : Int) (x y : Nat) (a b : Cause) (u v : Nat) :=
  compute g (some (split d)) x y (reason a) (reason b) = .ok (split d,some 30,u,v)

theorem balance_iff (g : Ground) (d : Int) (h : 0 ≤ d ∧ d ≤ 30)
    (x y : Nat) (a b : Cause) (u v : Nat) :
    balances g d x y a b u v ↔
    ∃ i j, cost g x a = some i ∧ cost g y b = some j ∧
      u = d.toNat + i ∧ v = burden d + j := by
  obtain ⟨hb,hp,_,_⟩ := amounts d h
  rw [balances,assessed g d h,result]
  cases cost g x a <;> cases cost g y b <;> simp [hb,hp,eq_comm]

theorem noDuplication (g : Ground) (d : Int) (h : 0 ≤ d ∧ d ≤ 30)
    (x y : Nat) (a b : Cause) (u v : Nat) (yes : balances g d x y a b u v) :
    ∃ i j, cost g x a = some i ∧ cost g y b = some j ∧ u + v = 50 + i + j := by
  obtain ⟨i,j,l,r,rfl,rfl⟩ := (balance_iff g d h x y a b u v).mp yes
  obtain ⟨hb,hp,_,total⟩ := amounts d h
  exact ⟨i,j,l,r,by omega⟩

end Obligations.Audit.BookAnnex
