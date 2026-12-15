import Audit.BookExpenseLinkAssessment
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000


theorem attached (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x : Nat) :
    evaluate (some s) x (.attributable .unjustifiedDemand) =
      .ok (s,some 30,s.bank,s.principal+x) := by
  conv =>
    lhs
    unfold evaluate
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  rfl


theorem unrelated (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x : Nat) :
    evaluate (some s) x .unrelated =
      .ok (s,some 30,s.bank,s.principal) := by
  conv =>
    lhs
    unfold evaluate
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  rfl


theorem unknownCause (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x : Nat) :
    evaluate (some s) (x+1) .unresolved =
      .error .lossCause := by
  conv =>
    lhs
    unfold evaluate
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  rfl


theorem otherBasis {packet position : Nat} (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x : Nat) :
    evaluate (some s) x (.attributable (.unreliableAnnex packet position)) =
      .ok (s,some 30,s.bank,s.principal) := by
  conv =>
    lhs
    unfold evaluate
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  rfl


theorem zeroUnknown (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) :
    evaluate (some s) 0 .unresolved =
      .ok (s,some 30,s.bank,s.principal) := by
  conv =>
    lhs
    unfold evaluate
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  rfl

end Obligations.Audit.BookExpenseLink
