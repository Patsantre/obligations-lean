import Audit.BookAnnexDocument
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

theorem both (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x y : Nat) (a b : Cause) :
    compute .both (some s) x y (reason a) (reason b) = result .both s x y a b := by
  conv =>
    lhs
    unfold compute
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

theorem demand (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x y : Nat) (a b : Cause) :
    compute .demand (some s) x y (reason a) (reason b) = result .demand s x y a b := by
  conv =>
    lhs
    unfold compute
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

theorem assessed (g : Ground) (d : Int) (h : 0 ≤ d ∧ d ≤ 30) (x y : Nat) (a b : Cause) :
    compute g (some (split d)) x y (reason a) (reason b) = result g (split d) x y a b := by
  cases g
  · exact demand _ (allocated d h) x y a b
  · exact document _ (allocated d h) x y a b
  exact both _ (allocated d h) x y a b

theorem undivided (g : Ground) (x y : Nat) (a b : Causation) :
    compute g none x y a b = .error .attribution := by cases g <;> rfl

end Obligations.Audit.BookAnnex
