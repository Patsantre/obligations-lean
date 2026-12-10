import Obligations.SuretyExtinction

namespace Obligations.SuretyExtinctionExamples
open Surety Security

private def loan (key face : Nat) : Installments Nat String :=
  ⟨key,"компания","банк",1,face,[⟨5,face⟩],by simp,[]⟩
private def f : RecoveryFile Nat String where
  loan := loan 1 100000
  terms := {
    id := 7, debtor := "компания", creditor := "банк", surety := "поручитель"
    formation := .writtenAgreement, scope := .specified 1, effectiveFrom := 0
    totalPaymentLimit := some 50000}

example :
    f.principalParts 6 = .ok ⟨50000,50000⟩ ∧
    (f.principalParts 6).map (·.apply 50000) = .ok ⟨0,50000,0,⟨50000,0⟩⟩ ∧
    (f.principalParts 6).map (·.apply 60000) = .ok ⟨10000,50000,0,⟨40000,0⟩⟩ ∧
    (f.principalParts 6).map (·.apply 50000 .securedFirstByAgreement) = .ok ⟨50000,0,0,⟨0,50000⟩⟩ ∧
    ({f with journal := [Receipt.mk 1 6 .principal 50000 none]}).principalParts 6 = .ok ⟨50000,0⟩ := by
  repeat' first | apply And.intro | rfl

example :
    let paid := {f with journal := [Receipt.mk 1 6 .principal 50000 none]}
    paid.principalParts 6 .securedFirstByAgreement = .ok ⟨0,50000⟩ ∧
    paid.collectiblePrincipal 6 = .ok 50000 ∧
    paid.collectiblePrincipal 6 {} none .securedFirstByAgreement = .ok 0 ∧
    ({paid with terms := {f.terms with effectiveFrom := 7}}).principalParts 7 .securedFirstByAgreement =
      .ok ⟨50000,0⟩ := ⟨rfl,rfl,rfl,rfl⟩

private def twoLoans (direction : PaymentAllocation.Direction Nat) := do
  let other := loan 2 60000
  let journal ← postAcrossLoans f other 7 70000 direction
  let first := (postedInstallments f.loan journal).position 7
  let second := (postedInstallments other journal).position 7
  let secured ← ({f with journal := journal}).principalParts 7
  return (first.balance, second.balance, secured.secured)

example :
    twoLoans .absent = .ok (90000,0,50000) ∧
    twoLoans (.atPayment 1) = .ok (30000,60000,30000) ∧
    twoLoans (.promptlyAfter 1) = .ok (30000,60000,30000) ∧
    twoLoans .late = .ok (90000,0,50000) ∧
    twoLoans (.atPayment 2) = .error (.allocation .exceedsDesignatedDebt) ∧
    twoLoans (.atPayment 3) = .error (.allocation .unknownContract) := by
  repeat' first | apply And.intro | rfl

private def endAt := EndEvent.debtorLiquidated ⟨12,2⟩
private def filing : Filing Nat String := ⟨1,7,"банк","поручитель",⟨12,1⟩,.court,50000⟩
private def onSurety (files : List (Filing Nat String)) :=
  (creditorClaims f 13 endAt files).map CreditorClaims.onSurety
private def receivable := some (Obligation.mk "поручитель" "банк" (.perform 50000))
example :
    onSurety [filing] = .ok receivable ∧
    (creditorClaims f 13 endAt [filing]).map CreditorClaims.onDebtor = .ok none ∧
    onSurety [{filing with route := .mandatoryPretrialClaim}] = .ok receivable ∧
    onSurety [{filing with route := .suretyInsolvencyRegister}] = .ok receivable ∧
    onSurety [{filing with route := .suretyLiquidationCommission}] = .ok receivable ∧
    onSurety [{filing with route := .informalDemand}] = .ok none ∧
    onSurety [{filing with respondent := "компания"}] = .ok none ∧
    onSurety [{filing with atTime := ⟨12,3⟩}] = .ok none ∧
    onSurety [{filing with atTime := ⟨12,2⟩}] = .error .simultaneousEvents ∧
    onSurety [{filing with principalClaimed := 20000}] = .ok (some ⟨"поручитель","банк",.perform 20000⟩) := by
  repeat' first | apply And.intro | rfl

example :
    (creditorClaims f 11 endAt).map CreditorClaims.onSurety = .ok receivable ∧
    (creditorClaims f 13 (.debtDischarged 12)).map CreditorClaims.onSurety = .ok none ∧
    (creditorClaims f 13 (.loanContractTerminated 12)).map CreditorClaims.onSurety = .ok receivable := by
  repeat' first | apply And.intro | rfl

-- Из двух одинаковых поступлений суд признал недействительным одно.
-- Прекратившийся на первый взгляд долг перед банком восстанавливается на 50 тыс.
private def payments : List (Receipt Nat) := [⟨1,8,.principal,50000,none⟩,⟨1,8,.principal,50000,none⟩]
private def reviewed (asOf : Nat) := do
  let paid := {f with journal := payments}
  let updated ← paid.afterAvoidance ⟨0,by decide⟩ 14 asOf
  creditorClaims updated asOf .none

example :
    (reviewed 13).map CreditorClaims.onDebtor = .ok none ∧
    (reviewed 13).map CreditorClaims.onSurety = .ok none ∧
    (reviewed 14).map CreditorClaims.onDebtor = .ok (some ⟨"компания","банк",.perform 50000⟩) ∧
    (reviewed 14).map CreditorClaims.onSurety = .ok receivable := by
  repeat' first | apply And.intro | rfl

end Obligations.SuretyExtinctionExamples
