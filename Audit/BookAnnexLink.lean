import Audit.BookAnnexNet
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

def agrees (o : BookBankGap.Field → Int) (g : Ground) (d : Int)
    (x y : Nat) (a b : Cause) (u v : Nat) :=
  o = BookExpenseLink.fields d ∧ balances g d x y a b u v ∧
    ∃ i j, cost g x a = some i ∧ cost g y b = some j ∧
      o .bank + i = (u : Int) ∧ o .principal + j = (v : Int)

theorem combine {o : BookBankGap.Field → Int} {g : Ground} {d : Int} {x y : Nat}
    {a b : Cause} {u v : Nat}
    (yes : BookBankGap.possible actual (some d) BookReadings.sarbash o)
    (h : balances g d x y a b u v) : agrees o g d x y a b u v := by
  obtain ⟨hd,rfl⟩ := (BookExpenseLink.ledger d o).mp yes
  obtain ⟨i,j,l,r,rfl,rfl⟩ := (balance_iff g d hd x y a b u v).mp h
  refine ⟨rfl,h,i,j,l,r,?_,(Int.ofNat_add _ _).symm⟩
  change ((split d).bank : Int) + i = _
  rw [(amounts d hd).1,Int.ofNat_add]

end Obligations.Audit.BookAnnex
