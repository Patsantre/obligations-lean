import Obligations.CoSurety
import Obligations.SecurityExamples

namespace Obligations.SuretyExamples
open Surety Security PluralObligation

private def loan := SecurityExamples.loan
private def terms : Terms Nat String where
  id := 71
  debtor := loan.debtor
  creditor := loan.creditor
  surety := "поручитель"
  formation := .writtenOfferAccepted
  scope := .specified loan.id
  effectiveFrom := 0
  totalPaymentLimit := some 400000

private def atDay (t : Terms Nat String) (day : Nat) (journal : List (Receipt Nat) := [])
    (status : LoanStatus := .binding) (demand : DemandFacts := {}) :=
  t.claim day [loanDebt loan status {} day journal {} demand] journal

-- Поручительство уже согласовано до выдачи займа. День 10 — последний
-- для первого взноса. У заёмщика в конце дня 14 уже учтены 150 000 ₽.
example :
    atDay terms 0 = .ok none ∧ atDay terms 10 = .ok none ∧
    atDay terms 11 = .ok (some ⟨"поручитель", "заимодавец", .perform 300000⟩) ∧
    atDay terms 14 = .ok (some ⟨"поручитель", "заимодавец", .perform 150000⟩) ∧
    atDay terms 20 = .ok (some ⟨"поручитель", "заимодавец", .perform 150000⟩) ∧
    atDay terms 21 = .ok (some ⟨"поручитель", "заимодавец", .perform 400000⟩) ∧
    atDay terms 24 = .ok none := by repeat' first | apply And.intro | rfl

private def restitution : LoanStatus := .invalid (.fixed ⟨18,18,by decide⟩)
private def receipt : Receipt Nat := ⟨17,20,.principal,100000,some 71⟩
example :
    let journal := [receipt]
    atDay terms 18 [] restitution = .ok none ∧
    atDay terms 19 journal restitution = .ok (some ⟨"поручитель","заимодавец",.perform 400000⟩) ∧
    (loanDebt loan restitution {} 20 journal).overduePrincipal = 350000 ∧
    atDay terms 20 journal restitution = .ok (some ⟨"поручитель","заимодавец",.perform 300000⟩) ∧
    atDay terms 20 [{receipt with under := none}] restitution =
      .ok (some ⟨"поручитель","заимодавец",.perform 350000⟩) := by repeat' first | apply And.intro | rfl

example :
    atDay {terms with formation := .notAgreed} 11 = .error .noAgreement ∧
    atDay {terms with formation := .oralAgreement} 11 = .error .invalidWriting ∧
    atDay {terms with scope := .undetermined} 11 = .error .unidentifiedDebt ∧
    atDay {terms with formation := .byLaw false} 11 = .error .statutoryFactsMissing ∧
    atDay {terms with formation := .byLaw true} 11 = atDay terms 11 ∧
    atDay {terms with effectiveFrom := 12} 11 = .ok none := by repeat' first | apply And.intro | rfl

private def sub := {terms with route := .subsidiary}
example :
    atDay sub 11 = .ok none ∧
    atDay sub 11 [] .binding {reply := .pending} = .ok none ∧
    atDay sub 11 [] .binding {reply := .refused, directlyRecoverable := 300000} = .ok none ∧
    atDay sub 11 [] .binding {reply := .reasonableTimeExpired, directlyRecoverable := 65000} =
      .ok (some ⟨"поручитель", "заимодавец", .perform 235000⟩) ∧
    atDay {terms with route := .agreedOrder} 11 [] .binding {reply := .refused} = .ok none ∧
    atDay {terms with route := .agreedOrder} 11 [] .binding {agreedConditionsMet := true} =
      atDay terms 11 := by repeat' first | apply And.intro | rfl

private def blanket : Terms Nat String :=
  {terms with
    scope := .allExistingAndFuture
    business := true
    totalPaymentLimit := some 500000}
private def rawLoan (i capital : Nat) : Installments Nat String :=
  ⟨i, loan.debtor, loan.creditor, 1, capital, [⟨10,capital⟩], by simp, []⟩
private def portfolio (journal : List (Receipt Nat)) := [loanDebt (rawLoan 1 400000) .binding {} 15 journal,
  loanDebt (rawLoan 2 350000) .binding {} 15 journal]
example :
    let journal : List (Receipt Nat) := [⟨1,12,.principal,200000,some 71⟩]
    let debts := portfolio journal
    blanket.amount 15 debts journal = .ok 300000 ∧
    blanket.amount 15 debts.reverse journal = .ok 300000 ∧
    blanket.amount 15 (portfolio []) [] = .ok 500000 ∧
    blanket.amount 15 (debts ++ debts) journal = .error .duplicateDebt ∧
    ({blanket with business := false}).amount 15 debts journal = .error .unsupportedBlanket ∧
    ({blanket with totalPaymentLimit := none}).amount 15 debts journal = .error .unsupportedBlanket ∧
    ({blanket with creditor := "иной банк"}).amount 15 debts journal = .ok 0 := by repeat' first | apply And.intro | rfl

-- Убытки от невыполненного ремонта. Пересчёт зачётной неустойки —
-- из § 5 этой главы. Причитающиеся суммы и издержки здесь установлены.
private def repair : Debt Nat String where
  id := 9
  debtor := "подрядчик"
  creditor := "заказчик"
  overduePrincipal := 0
  charges := {
    compensation := (Penalty.Decision.mk 6000 5200 3000).compensation .offset 7500
    recoveryCosts := 2000}
private def forRepair : Terms Nat String :=
  {terms with
    scope := .specified 9
    debtor := repair.debtor
    creditor := repair.creditor
    totalPaymentLimit := none}
example :
    forRepair.claim 18 [repair] [] = .ok (some ⟨"поручитель","заказчик",.perform 9500⟩) ∧
    forRepair.amount 18 [repair] [⟨9,18,.penalty,1000,none⟩] = .ok 8500 ∧
    ({forRepair with covers := fun part => part == Component.damages}).amount 18 [repair] [] = .ok 4500 ∧
    forRepair.amount 18 [{repair with charges := {repair.charges with damagesEstablished := false}}] [] =
      .error .valuationRequired := by repeat' first | apply And.intro | rfl

-- Утрата части выручки из-за обременения залога. Суммы учитывают
-- приоритет третьих лиц и остаток требования первоначального кредитора.
private def impaired : Impairment := ⟨⟨400000,100000⟩, ⟨220000,100000⟩,true,true,true,false⟩
private def lossCase (t : Terms Nat String) (e : Impairment) :=
  t.amount 19 [loanDebt loan restitution {} 19 []] [] (some (17,e))
example :
    lossCase terms impaired = .ok 220000 ∧
    lossCase terms {impaired with attributableToCreditor := false} = .ok 400000 ∧
    lossCase terms {impaired with reasonableRelianceProved := false} = .ok 400000 ∧
    lossCase terms {impaired with existedAtFormation := false} = .ok 400000 ∧
    lossCase {terms with citizen := true} {impaired with agreedWaiver := true} = .ok 220000 ∧
    lossCase terms {impaired with agreedWaiver := true} = .ok 400000 := by repeat' first | apply And.intro | rfl

-- Четыре поручителя из примера на с. 145. Метки 0–3 — поручители,
-- 4 — кредитор, 5 — заёмщик. Числа для расчёта выбраны здесь.
private def parties : Parties Nat 4 :=
  ⟨by decide, Fin.val, fun _ _ eq => Fin.ext eq, 4, fun i => Nat.ne_of_lt i.isLt⟩
private def quarters := Division.equal 4 250000
private def divided : JointCoverage 4 1000000 := .divided quarters
private def allFour : JointCoverage 4 1000000 := .whole
example :
    let a := (JointAccount.start divided).post (.surety 0) 250000
    a.creditorClaims parties 5 0 = (some ⟨5,4,.perform 750000⟩,none) ∧
    a.creditorClaims parties 5 1 = (some ⟨5,4,.perform 750000⟩,some ⟨1,4,.perform 250000⟩) := by repeat' first | apply And.intro | rfl

example :
    let a := (JointAccount.start allFour).post (.surety 0) 1000000
    a.creditorClaims parties 5 2 = (none,none) ∧
    a.contribution quarters parties 0 2 0 =
      .ok (some ⟨2,0,.perform 250000⟩) ∧
    Undertakings.joint.internalRight = .contributionAccordingToShares ∧
    Undertakings.separate.internalRight = .transferredCreditorRights := by repeat' first | apply And.intro | rfl

example :
    let a := (JointAccount.start allFour).post (.debtor 0) 1000000
    a.creditorClaims parties 5 2 = (none,none) ∧
    a.contribution quarters parties 0 2 0 = .error "Требуется полное исполнение одним сопоручителем" := by
  exact ⟨rfl, rfl⟩

end Obligations.SuretyExamples
