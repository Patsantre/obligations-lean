import Audit.BookExpenseLinkCosts
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def agrees (o : BookBankGap.Field → Int) (d : Int) (x : Nat) (c : Causation) (b p : Nat) :=
  o = fields d ∧ settled d x c b p ∧
    o .bank = b ∧ ∃ e, extra x c = some e ∧ o .principal + e = (p : Int)

theorem combine {o : BookBankGap.Field → Int} {d : Int} {x : Nat} {c : Causation} {b p : Nat}
    (h : BookBankGap.possible actual (some d) BookReadings.sarbash o) (net : settled d x c b p) :
    agrees o d x c b p := by
  obtain ⟨bound,eq⟩ := (ledger d o).mp h
  obtain ⟨hb,e,he,hp⟩ := (cost_iff d bound x c b p).mp net
  refine ⟨eq,net,?_,e,he,?_⟩
  · rw [eq,hb]
    exact congrArg Int.ofNat (amounts d bound).1
  rw [eq,hp]
  exact (Int.ofNat_add _ _).symm

end Obligations.Audit.BookExpenseLink
