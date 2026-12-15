import Audit.BookAnnexFile
namespace Obligations.Audit.BookAnnex
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookBankGap (actual)
open BookBeneficiary (Point)
open BookUnified (burden ledger105)
open BookExpenseLink (recourse evidence split allocated amounts)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

inductive Cause where | demand | document | other | unknown deriving DecidableEq
def reason : Cause → Causation
  | .demand => .attributable .unjustifiedDemand
  | .document => .attributable doc
  | .other => .unrelated
  | .unknown => .unresolved

def cost (g : Ground) (n : Nat) : Cause → Option Nat
  | .demand => some (if g == .document then 0 else n)
  | .document => some (if g == .demand then 0 else n)
  | .other => some 0
  | .unknown => if n = 0 then some 0 else none

def result (g : Ground) (s : Shares) (x y : Nat) (a b : Cause) :
    Except BeneficiaryLiability.Issue (Shares × Option Nat × Nat × Nat) :=
  match cost g x a, cost g y b with
  | some u, some v => .ok (s,some 30,s.bank + u,s.principal + v)
  | _, _ => .error .lossCause

theorem document (s : Shares) (ok : allocate ⟨30,420,0⟩ 50 (some s) = .ok s) (x y : Nat) (a b : Cause) :
    compute .document (some s) x y (reason a) (reason b) = result .document s x y a b := by
  conv =>
    lhs
    unfold compute
    arg 2
    whnf
    pattern allocate _ _ _
    change allocate ⟨30,420,0⟩ 50 (some s)
    rw [ok]
  cases a <;> cases b <;> first | rfl | (cases x <;> first | rfl | (cases y <;> rfl))

end Obligations.Audit.BookAnnex
