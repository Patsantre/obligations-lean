import Obligations.SuretySubrogation
import Obligations.SuretySetoff
import Obligations.SecurityExamples

namespace Obligations.SuretyDefenceExamples
open Surety Security

private def promise (key : Nat) (debtor creditor : String) : Terms Nat String where
  id := 71
  debtor := debtor
  creditor := creditor
  surety := "поручитель"
  formation := .writtenAgreement
  scope := .specified key
  effectiveFrom := 0

private def exchange : ReciprocalPerformance.Exchange String Nat :=
  ⟨"поставщик","покупатель",10,12000,by decide,by decide,id,id⟩
private def trade : ReciprocalPerformance.Terms where
  deadline := fun s =>
    let day := if s = .provider then 10 else 12
    .agreed (.fixed ⟨day,day,Nat.le_refl _⟩)
private def four : ReciprocalPerformance.Journal := [⟨.provider,10,4⟩,⟨.customer,11,24000⟩]

private def tradeClaim (terms : ReciprocalPerformance.Terms) (journal : ReciprocalPerformance.Journal)
    (day : Nat) (raised : Bool) (stance := DebtorPosition.silent) (ban := false) := do
  let (d,h) ← saleDispute exchange 9 terms journal day raised
  return (promise 9 exchange.customer exchange.provider).claim day [d] [] none
    (some {h with debtorPosition := stance, contractualBan := ban})

example :
    tradeClaim trade [] 13 true .admittedDebt true = .ok (.ok none) ∧
    tradeClaim trade four 13 true .waivedObjections true =
      .ok (.ok (some ⟨"поручитель","поставщик",.perform 24000⟩)) ∧
    tradeClaim trade (⟨.provider,15,6⟩ :: four) 15 true .admittedDebt =
      .ok (.ok (some ⟨"поручитель","поставщик",.perform 96000⟩)) := ⟨rfl,rfl,rfl⟩

-- Условие разрешает судебное требование без предварительной поставки.
-- Самостоятельное право приостановления сохранено и принадлежит поручителю.
example :
    let special := {trade with courtWithoutOwnPerformance := fun side => side == .provider}
    tradeClaim special [] 13 false =
      .ok (.ok (some ⟨"поручитель","поставщик",.perform 120000⟩)) ∧
    tradeClaim special [] 13 true .admittedDebt true = .ok (.ok none) := ⟨rfl,rfl⟩

private def loan := SecurityExamples.loan
private def terms := promise loan.id loan.debtor loan.creditor
private def counter : Counterclaim Nat String := ⟨24,loan.creditor,loan.debtor,100000,11,true,true⟩
private def hearing : Hearing Nat String :=
  {secured := 17, direct := .itemized counter 40000, invokesSetoff := true, contractualBan := true}
private def review (t : Terms Nat String) (day : Nat) (h : Hearing Nat String)
    (journal : List (Receipt Nat) := []) :=
  let d := loanDebt loan .binding {} day journal {} {reply := .refused}
  t.amount day [d] journal none (some h)

example :
    review terms 11 hearing = .ok 200000 ∧
    review terms 11 {hearing with invokesSetoff := false} = .ok 300000 ∧
    review terms 11 {hearing with direct := .itemized {counter with passivePerformableFrom := 12} 0} = .ok 300000 ∧
    review terms 11 {hearing with direct := .itemized {counter with creditor := "третье лицо"} 0} = .ok 300000 ∧
    review terms 11 {hearing with direct := .itemized {counter with homogeneous := false} 0} = .ok 300000 ∧
    review terms 11 {hearing with direct := .itemized {counter with legallyAvailable := false} 0} = .ok 300000 ∧
    review {terms with route := .subsidiary} 11 hearing = .ok 160000 ∧
    review {terms with route := .subsidiary} 11 {hearing with invokesSetoff := false} = .ok 160000 := by
  repeat' first | apply And.intro | rfl

-- Одна декларация погашает встречные суммы. Поручитель использует тот
-- же журнал, в котором выполнено списание с каждого из двух долгов.
private def notice : OffsetNotice Nat String := ⟨loan,counter,[],loan.creditor,100000,11,some 12⟩
example :
    let posted : List (Receipt Nat) := [⟨17,11,.principal,100000,none⟩, ⟨24,11,.principal,100000,none⟩]
    notice.journalAt 11 = .ok [] ∧ notice.journalAt 12 = .ok posted ∧
    ({notice with declarant := "поручитель"}).journalAt 12 = .error .cannotSetOff ∧
    (loanDebt loan .binding {} 11 []).overduePrincipal = 300000 ∧
    (loanDebt loan .binding {} 12 posted).overduePrincipal = 200000 ∧
    (notice.journalAt 12).map (fun j => review terms 12 hearing j) = .ok (.ok 200000) ∧
    review terms 11 {hearing with secured := 24} = .ok 300000 ∧
    review terms 11 {hearing with personalLimitation := .expiredWithoutPlea} = .ok 200000 ∧
    review terms 11 {hearing with personalLimitation := .expiryPleadedBySurety} = .ok 0 ∧
    review terms 11 {hearing with underlyingLimitation := .expiryPleadedBySurety, debtorPosition := .admittedDebt} =
      .ok 0 ∧ hearing.banIsVoid = true := by
  repeat' first | apply And.intro | rfl

private def termLoan (amount : Nat) : Installments Nat String :=
  ⟨51,"заёмщик","банк",1,amount,[⟨5,amount⟩],by simp,[]⟩
private def file (face paid : Nat) : RecoveryFile Nat String where
  terms := promise 51 "заёмщик" "банк"
  loan := termLoan face
  journal := [⟨51,8,.principal,paid,some 71⟩]

-- Размеры долга и наследства взяты с с. 150–151. Для определённости
-- один наследник принял всё имущество, иных долгов и выплат нет.
example :
    let before := file 50000000 50000000
    let heir : Heir String := ⟨"наследник",40000000,0⟩
    let d := loanDebt before.loan .binding {} 7 before.journal
    before.terms.claim 7 [d] before.journal =
      .ok (some ⟨"поручитель","банк",.perform 50000000⟩) ∧
    before.balances 8 = .ok ⟨0,50000000⟩ ∧
    heir.claim "поручитель" (before.unreimbursed 8) =
      some ⟨"наследник","поручитель",.perform 40000000⟩ := ⟨rfl,rfl,rfl⟩

-- Числа со с. 151–152. Стороны могут изменить очередность соглашением.
example :
    let f := file 10000000 5000000
    f.balances 7 = .ok ⟨10000000,0⟩ ∧ f.balances 8 = .ok ⟨5000000,5000000⟩ ∧
    ((f.balances 8).bind (·.distribute 6000000)) = .ok ⟨5000000,1000000,0,⟨0,4000000⟩⟩ ∧
    ((f.balances 8).bind (·.distribute 6000000 (.agreed 3000000))) =
      .ok ⟨3000000,3000000,0,⟨2000000,2000000⟩⟩ ∧
    ((f.balances 8).bind (·.distribute 6000000 (.agreed 6000000))) = .error .invalidAllocation ∧
    f.handover 7 0 0 true = .ok (none,none) ∧
    f.handover 8 0 0 true = .ok
      (some ⟨"банк","поручитель",.perform (.provideDocuments 51 5000000)⟩,
       some ⟨"банк","поручитель",.perform (.handOverSecurityRights 51 5000000)⟩) ∧
    f.handover 9 5000000 5000000 true = .ok (none,none) := by
  repeat' first | apply And.intro | rfl

-- Учебная годовая ставка 3,65 %. 100 тыс. на три дня дают 30 ₽.
-- После возврата 40 тыс. во второй день начисляется 10 + 10 + 6 ₽.
private def simpleInterest := RecoveryChoice.interestOnPayment 8 (fun _ => (.common,some 365)) .exact 0
example :
    let f := file 100000 100000
    let repaid := {f with returnedToSurety := [⟨10,40000⟩]}
    f.againstDebtor 11 5 simpleInterest = .ok (some ⟨"заёмщик","поручитель",.perform 100030⟩) ∧
    repaid.againstDebtor 11 5 simpleInterest =
      .ok (some ⟨"заёмщик","поручитель",.perform 60026⟩) ∧
    repaid.againstDebtor 11 5 (.originalTerms 900) 75 =
      .ok (some ⟨"заёмщик","поручитель",.perform 60975⟩) ∧
    f.againstDebtor 11 12 simpleInterest = .ok none ∧
    f.againstDebtor 11 5 simpleInterest 0 (.special 0) = .ok none ∧
    f.againstDebtor 11 5 (.interestOnPayment 8 (fun _ => (.common,none)) .exact 0) =
      .error (.rateOrPeriod .rateMissing) := by
  repeat' first | apply And.intro | rfl

-- 90 тыс. основного долга и 10 тыс. процентов приняты одним кредитором
-- от поручителя. При втором способе расчёта база по ст. 395 равна 100 тыс.
example :
    let f := file 90000 90000
    let paid := {f with journal := f.journal ++ [Receipt.mk 51 8 .interest 10000 (some 71)]}
    paid.balances 8 {interest := 10000} = .ok ⟨0,100000⟩ ∧
    paid.againstDebtor 9 5 simpleInterest = .ok (some ⟨"заёмщик","поручитель",.perform 100010⟩) ∧
    paid.againstDebtor 7 5 (.originalTerms 0) 0 (.special 1000) = .ok none ∧
    ({paid with terms := promise 99 "заёмщик" "банк"}).balances 9 = .error .differentDebt := by
  repeat' first | apply And.intro | rfl

end Obligations.SuretyDefenceExamples
