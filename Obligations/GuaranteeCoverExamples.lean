import Obligations.GuarantorLiability
import Obligations.BeneficiaryLiability
import Obligations.GuaranteePresentationExamples

namespace Obligations.GuaranteeCoverExamples
open IndependentGuarantee Variation
open GuaranteePresentationExamples (assigned claim file policy)

private def t (d h : Nat) : Moment := ⟨d,h⟩
private def fund := {assigned with caseData := {assigned.caseData with paymentOrder := fun _ => some 10}}
private def mandate : Recourse String String := {demands := [⟨claim.demandAt (t 18 16),16⟩]}
private def contract (rules : Cover.Rules) (start := t 1 9) : Cover.Agreement String String :=
  ⟨"Г","поставщик","банк",start,rules⟩
private def onTerms (r : Cover.Rules) : Cover.Account String String := {agreement := some (contract r)}
private def principal (n : Nat) := Money.paymentDuty "поставщик" "банк" (Transfer.mk (.money "RUB")) n
private def account (f : File String String) (m : Recourse String String) (atTime := t 31 18) :=
  (f.recovery m atTime).map (fun r => (r.regular,r.byAgreement,r.bySeparatePermission,r.onPrincipal))
private def recovered (m : Recourse String String) (atTime := t 31 18) := account fund m atTime

example :
    let insured := {mandate with cover := onTerms {proper := .none}}
    let limited := {mandate with cover := onTerms {proper := .upTo 20000},repaid := [(t 26 11,5000)]}
    let later := {mandate with cover := {agreement := some (contract {proper := .none} (t 24 11))}}
    let other := {mandate with cover := {agreement := some {(contract {proper := .none}) with principal := "другой"}}}
    recovered mandate (t 24 9) = .ok (0,0,0,none) ∧
    recovered mandate = .ok (30000,0,0,principal 30000) ∧
    recovered insured = .ok (0,0,0,none) ∧ recovered limited = .ok (20000,0,0,principal 15000) ∧
    recovered later = .ok (30000,0,0,principal 30000) ∧ recovered other = .ok (30000,0,0,principal 30000) ∧
    account assigned later = .error .orderOfPayment := by repeat' first | apply And.intro | rfl

-- Банк выплатил больше установленной суммы. Те же 30 000 отклонения
-- могут одновременно подпадать под договор и отдельное одобрение.
private def excess := {fund with caseData := {fund.caseData with receipts :=
  [⟨"Г","Т","банк","фонд",.money "RUB",24,140000⟩]}}
private def permission (limit : Nat) : PaymentPermission String String :=
  ⟨"Г","Т","банк","поставщик",t 24 10,t 26 12,limit⟩

example :
    let m := {mandate with cover := onTerms {irregular := .upTo 30000},permissions := [permission 135000]}
    account excess mandate = .ok (100000,0,0,principal 100000) ∧
    account excess m (t 26 11) = .ok (100000,30000,0,principal 130000) ∧
    account excess m = .ok (100000,30000,5000,principal 135000) ∧
    account excess {m with cover := onTerms {proper := .none,irregular := .upTo 30000}} =
      .ok (0,30000,5000,principal 35000) := by repeat' first | apply And.intro | rfl

-- Обязательное приложение отсутствует даже после получения требования.
private def incomplete := {claim with main := {claim.main with annexes := claim.main.annexes.drop 1}}
private def irregular := let f := file policy incomplete
  {f with caseData := {f.caseData with
    receipts := [⟨"Г","Т","банк","покупатель",.money "RUB",24,30000⟩]
    paymentOrder := fun _ => some 10}}
private def unbacked : Recourse String String := {demands := [⟨incomplete.demandAt (t 20 17),17⟩]}
example :
    let confirm := permission 50000
    irregular.filingStatus "Т" (t 25 8) = .ok (.defective (.missing "платёжное поручение")) ∧
    account irregular unbacked = .ok (0,0,0,none) ∧
    account irregular {unbacked with permissions := [confirm]} = .ok (0,0,30000,principal 30000) ∧
    account irregular {unbacked with cover := onTerms {irregular := .full}} = .ok (0,30000,0,principal 30000) := by
  repeat' first | apply And.intro | rfl

private def interestPaid : Cover.Settlement String String :=
  ⟨"банк",⟨"Г","Т","фонд","RUB",t 31 16,210,some true⟩⟩
private def interestAccount (payer := "банк") : Cover.Account String String :=
  {settlements := [("проценты",{interestPaid with payer := payer})]}
private def approve (cap : Nat) : Cover.Consent String String :=
  ⟨"Г","банк","поставщик","проценты",t 31 17,cap⟩
private def rates : GuarantorLiability.Interest := {calendar := fun _ => ⟨.common,none,some 3650,none⟩}
private def beforeFund (a : Cover.Account String String) (atTime := t 31 18) :=
  let p : GuaranteeResponse.Proceedings String String := {guarantee := "Г",demand := "Т"}
  let e : GuarantorLiability.Evidence String String := {guarantee := "Г",demand := "Т",cash := "RUB"}
  (GuarantorLiability.assess fund p (e.withCoverPayments a) rates atTime).map fun r =>
    (r.interest,r.satisfied,r.additional)
private def betweenParties (a : Cover.Account String String) (atTime := t 31 18) :=
  (fund.recovery {mandate with cover := a} atTime).map fun r => (r.ownLiability,r.onPrincipal)

example :
    let emptyBook := onTerms {ownLiability := .full}
    let paid := interestAccount
    let consent := {paid with consents := [approve 210]}
    let split := {paid with agreement := some (contract {ownLiability := .upTo 100}),consents := [approve 150]}
    let refund := {split with refunds := [("возврат",⟨"проценты",t 31 18,50⟩),("возврат",⟨"проценты",t 31 18,50⟩)]}
    beforeFund emptyBook = .ok (210,0,Money.paymentDuty "банк" "фонд" (Transfer.mk (.money "RUB")) 210) ∧
    betweenParties emptyBook = .ok (⟨0,0,0,0⟩,principal 30000) ∧
    beforeFund paid = .ok (210,210,none) ∧ betweenParties paid = .ok (⟨210,0,0,0⟩,principal 30000) ∧
    betweenParties consent (t 31 16) = .ok (⟨210,0,0,0⟩,principal 30000) ∧
    betweenParties consent = .ok (⟨210,210,0,210⟩,principal 30210) ∧
    betweenParties {paid with agreement := emptyBook.agreement} = .ok (⟨210,210,0,210⟩,principal 30210) ∧
    betweenParties {paid with consents := [{(approve 210) with payment := "другая проводка"}]} =
      .ok (⟨210,0,0,0⟩,principal 30000) ∧
    betweenParties refund = .ok (⟨210,150,50,100⟩,principal 30100) ∧
    beforeFund (interestAccount "третье лицо") = .ok (210,210,none) ∧
    betweenParties {(interestAccount "третье лицо") with agreement := emptyBook.agreement} =
      .ok (⟨0,0,0,0⟩,principal 30000) := by repeat' first | apply And.intro | rfl

example :
    let paid := {interestAccount with consents := [approve 210]}
    let repeatRow := {paid with settlements := paid.settlements ++ paid.settlements}
    let bad := {interestPaid with receipt := {interestPaid.receipt with amount := 211}}
    let twice := {paid with refunds := [("возврат",⟨"проценты",t 31 18,50⟩)]}
    betweenParties repeatRow = .ok (⟨210,210,0,210⟩,principal 30210) ∧
    betweenParties {paid with settlements := ("проценты",bad) :: paid.settlements} =
      .error (.cover .conflictingRecord) ∧
    recovered {mandate with cover := twice,credits := some [("возврат",⟨t 31 18,.principal,some "Т",50⟩)]} =
      .error .repaymentRecord ∧
    betweenParties {paid with refunds := [("иной",⟨"проценты",t 30 18,50⟩)]} = .error (.cover .refund) := by
  repeat' first | apply And.intro | rfl

-- По ст. 375.1 потери от необоснованного требования и расход банка за
-- собственную просрочку имеют разные причины даже при одном бенефициаре.
example :
    let loss : BeneficiaryLiability.Dossier String String := {
      guarantee := "Г",demand := "Т",respondent := "покупатель"
      findings := [⟨t 27 10,[.unjustifiedDemand],some 0⟩]}
    let row := {interestPaid with receipt := {interestPaid.receipt with beneficiary := "покупатель"}}
    let m := {unbacked with cover := {
      agreement := some (contract {ownLiability := .full})
      settlements := [("санкция",row)], refunds := [("возврат процентов",⟨"санкция",t 31 17,210⟩)]}}
    let disputed := {m with cover := {m.cover with
      refunds := []
      settlements := [("санкция",{row with receipt := {row.receipt with discharges := none}})]}}
    let capital := fun book => (BeneficiaryLiability.assess irregular book loss (t 31 18)).map fun a =>
      (a.bankBalance,a.principalBalance,a.bankCapitalCeiling)
    capital m = .ok (30000,0,some 30000) ∧ capital disputed = .ok (30000,0,some 30000) ∧
    account irregular disputed = .error (.cover .title) := by repeat' first | apply And.intro | rfl

end Obligations.GuaranteeCoverExamples
