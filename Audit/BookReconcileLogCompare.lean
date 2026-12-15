import Audit.BookReconcileLogReduction
namespace Obligations.Audit.BookReconcileLog
open BookTransferLog
open BookBankGap (actual)
open BookRecoup (Credit)
open Surety (Moment)
open IndependentGuarantee.Variation (byTime)
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open BookCoercion (Reading)
open BookAuthorArchive (Queries asks)
open BookUnified (burden)
variable (mode : Reading) (date : Bool) (d : Int) (court : Nat) (qs : Queries)
    (xs : List Back) (ys : List Refund) (rs : Report) (x : Nat) (c : Causation) (u v : Nat)

def result (ys : List Refund) (d : Nat) :=
  let doc := {BookRecoup.claim true 0 with
    allocation := fun s _ => if s.principal = 420 then some ⟨d,50-d,0⟩
      else if s.principal = 410 then some ⟨25,25,0⟩ else none
    restored := ys}
  (assess (BookBank.file BookUnified.ledger105 true) (account [first,second]) doc actual.cut).map
    fun a => (a.bankBalance,a.principalBalance,a.bankCapitalCeiling)

theorem transport (out : List Refund) (eq : restorationRows ys actual.cut = .ok out) :
    (∀ n, result ys n = result out n) ∧
      (reconciled mode date d court qs [first,second] ys rs x c u v ↔
       reconciled mode date d court qs [first,second] out rs x c u v) := by
  constructor
  · intro n
    unfold result
    have k := eq.trans (idempotent _ _ _ eq).symm
    apply congrArg (fun y : Except Issue (Award String String) =>
      y.map (fun a => (a.bankBalance,a.principalBalance,a.bankCapitalCeiling)))
    exact sameAssessment _ _ _ _ _ k
  rw [←exact105,←exact105,check_exact,check_exact]
  exact unchanged _ _ _ _ _ _ _ _ _ _ _ _ _ (canonical _ _ _ eq) (fun _ _ => Iff.rfl)

end Obligations.Audit.BookReconcileLog
