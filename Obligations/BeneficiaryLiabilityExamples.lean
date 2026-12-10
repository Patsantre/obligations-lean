import Obligations.BeneficiaryLiability
import Obligations.GuaranteeReviewExamples
import Obligations.InterestForUse

namespace Obligations.BeneficiaryLiabilityExamples
open IndependentGuarantee Variation Presentation BeneficiaryLiability
open GuaranteePresentationExamples (file policy claim assigned)

private def t (day hour : Nat) : Moment := ⟨day,hour⟩
private def rawFile := file policy
private def rub : Subject String := .money "RUB"
private def receipt (day amount : Nat) (id := "Т") (toP := "покупатель") : Receipt String String :=
  ⟨"Г",id,"банк",toP,rub,day,amount⟩
private def paid : Variation.File String String := {rawFile with caseData :=
  {rawFile.caseData with receipts := [receipt 25 100000],paymentOrder := fun _ => some 12}}
private def mandate : Recourse String String := {demands := [⟨claim.demandAt (t 20 17),17⟩]}
private def ground := Basis.unjustifiedDemand
private def falseCalculation := Basis.unreliableAnnex 0 1
private def fact (grounds : List Basis) (legitimate := some 0) : Finding := ⟨t 27 10,grounds,legitimate⟩
private def dispute : Dossier String String := {
  guarantee := "Г", demand := "Т", respondent := "покупатель", findings := [fact [ground]]}
private def row (id : String) (day : Nat) (payer : Reimburser) (n : Nat)
    (demand : Option String := some "Т") : String × Reimbursement String :=
  (id,⟨t day 10,payer,demand,n⟩)
private def direct := row "платёж поставщика" 28 .principal 30000
private def security := row "платёж поручителя" 29 .surety 10000
private def settled := {mandate with credits := some [security,direct,direct]}
private def balances (f : Variation.File String String) (m : Recourse String String)
    (d : Dossier String String) (now : Moment) :=
  (assess f m d now).map (fun a => (a.bankBalance,a.principalBalance,a.paymentLoss.surety))
private def check (m := mandate) (d := dispute) (day := 32) := balances paid m d (t day 18)
private def duty (who : String) (n : Nat) := Money.paymentDuty "покупатель" who (Transfer.mk rub) n

-- Та же внешняя проверка § 19 и последующее установление обстоятельств § 20.
example :
    let reviewed := Examination.examine paid "Т" [⟨"Г","Т","банк",t 24 9,.recognized⟩] (t 24 10)
    (reviewed.map fun r => r.map Examination.Report.outstanding) =
      .ok (some (Money.paymentDuty "банк" "покупатель" (Transfer.mk rub) 100000)) ∧
    check settled dispute 26 = .error .findingUnknown ∧
    check settled dispute 27 = .ok (100000,0,0) ∧
    check settled dispute 28 = .ok (70000,30000,0) ∧
    check settled dispute 29 = .ok (60000,30000,10000) ∧
    ((paid.recovery settled (t 30 18)).map fun r => (r.regular,r.repaid,r.onPrincipal)) =
      .ok (100000,40000,Money.paymentDuty "поставщик" "банк" (Transfer.mk rub) 60000) ∧
    ((assess paid settled dispute (t 30 18)).map fun a => (a.toGuarantor,a.toPrincipal)) =
      .ok (duty "банк" 60000,duty "поставщик" 30000) := by
  repeat' first | apply And.intro | rfl

example :
    let both := {dispute with findings := [fact [ground,falseCalculation]]}
    let onlyDoc := {dispute with findings := [fact [falseCalculation]]}
    let truthful := {dispute with findings := [fact []]}
    let later := {dispute with findings := [fact [],⟨t 31 10,[ground],some 0⟩]}
    check settled both = .ok (60000,30000,10000) ∧
    check settled onlyDoc = .ok (60000,30000,10000) ∧
    check settled truthful = .ok (0,0,0) ∧
    check settled later 30 = .ok (0,0,0) ∧
    check settled later 31 = .ok (60000,30000,10000) ∧
    check settled {dispute with findings := [fact [.unreliableAnnex 0 5]]} = .error .conductUnproved ∧
    check settled {dispute with findings := [fact [ground],fact []]} = .error .conflictingEvidence ∧
    check settled {dispute with findings := [fact [falseCalculation] none]} = .error .causalAmount := by
  repeat' first | apply And.intro | rfl

private def interest : Expense :=
  let perDay := InterestForUse.dailyAmount direct.2.amount 1825 .common
  ⟨.principal,t 30 18,2 * perDay.numerator / perDay.denominator,.attributable ground⟩
private def forensic : Expense := ⟨.guarantor,t 26 9,1500,.attributable falseCalculation⟩
private def outOfPocket := {dispute with
  findings := [fact [ground,falseCalculation]]
  expenses := [("проценты",interest),("проценты",interest),("экспертиза",forensic),
    ("обычные расходы",⟨.guarantor,t 27 10,500,.unrelated⟩)]}
private def cover (who : Victim) (head : Head String) (day n : Nat) : Restoration String :=
  ⟨who,head,t day 17,n⟩

example :
    let restored := {outOfPocket with restored := [
      ("1",cover .guarantor .capital 31 20000),("1",cover .guarantor .capital 31 20000),
      ("2",cover .principal (.expense "проценты") 31 5)]}
    let onlyDoc := {dispute with findings := [fact [falseCalculation]]}
    let noPay := {onlyDoc with expenses := [("экспертиза",forensic)]}
    let uncertain := {dispute with expenses := [("не установлен источник",⟨.principal,t 28 11,1000,.unresolved⟩)]}
    check settled outOfPocket 29 = .ok (61500,30000,10000) ∧
    interest.amount = 30 ∧
    check settled outOfPocket 30 = .ok (61500,30030,10000) ∧
    check settled restored 31 = .ok (41500,30025,10000) ∧
    ((assess paid settled restored (t 31 18)).map Award.bankCapitalCeiling) = .ok (some 40000) ∧
    balances rawFile mandate noPay (t 30 18) = .ok (1500,0,0) ∧
    check settled uncertain = .error .lossCause ∧
    check settled {dispute with restored := [("1",cover .guarantor .capital 27 100000)]} =
      .error .doubleRecovery := by repeat' first | apply And.intro | rfl

private def sale : Sale String (String × Nat) := ⟨"поставщик","покупатель",("прибор",10),100000⟩
private def supply : Supply String String (SaleAct (String × Nat)) := {
  contract := "возврат аванса",currency := "RUB"
  sale := ReciprocalPerformance.Exchange.ofSale sale 10000 (by decide) (by decide) (by decide)
  journal := [⟨.customer,3,100000⟩,⟨.provider,17,6⟩],completeThrough := 35}
private def supplyDispute (m : Recourse String String) (allocation : Option Shares) := do
  let justified ← supportedAdvance paid "Т" supply (.dueFrom 18) (t 27 10)
  let d := {dispute with findings := [fact [ground] (some justified)], allocation := fun _ _ => allocation}
  balances paid m d (t 32 18)

example :
    let partialReturn := {mandate with repaid := [(t 28 10,30000)]}
    let wholeReturn := {mandate with repaid := [(t 28 10,100000)]}
    supportedAdvance paid "Т" supply (.dueFrom 18) (t 27 10) = .ok 40000 ∧
    supportedAdvance paid "Т" {supply with completeThrough := 18} (.dueFrom 18) (t 27 10) = .error .causalAmount ∧
    supplyDispute mandate none = .ok (60000,0,0) ∧
    supplyDispute partialReturn none = .error .attribution ∧
    supplyDispute partialReturn (some ⟨50000,10000,0⟩) = .ok (50000,10000,0) ∧
    supplyDispute partialReturn (some ⟨20000,40000,0⟩) = .error .attribution ∧
    supplyDispute wholeReturn none = .ok (0,60000,0) := by repeat' first | apply And.intro | rfl

-- Получивший платёж фонд не предъявлял спорного требования до уступки.
example :
    let old : Recourse String String := {demands := [⟨claim.demandAt (t 18 16),16⟩]}
    let result := assess assigned old dispute (t 28 18)
    (result.map fun a => a.toGuarantor) = .ok (duty "банк" 30000) ∧
    balances assigned old {dispute with respondent := "фонд"} (t 28 18) = .error .wrongCase ∧
    check {settled with repaid := [(t 28 10,30000)]} = .ok (60000,30000,10000) ∧
    check {settled with repaid := [(t 28 10,31000)]} = .error (.guarantee .repaymentRecord) ∧
    check {mandate with credits := some [direct,(direct.1,{direct.2 with amount := 31000})]} =
      .error (.guarantee .repaymentRecord) := by repeat' first | apply And.intro | rfl

private def twoDemands : Variation.File String String :=
  let other := {claim with main := {claim.main with demand := "Т2"}}
  {paid with caseData := {paid.caseData with
    filings := some [claim,other],receipts := [receipt 25 40000,receipt 26 20000 "Т2"]}}
private def twoMandate : Recourse String String :=
  let second := {claim.demandAt (t 20 17) with id := "Т2"}
  {mandate with demands := mandate.demands ++ [⟨second,17⟩]}

example :
    let amounts := fun rows => balances twoDemands {twoMandate with credits := some rows} dispute (t 32 18)
    amounts [row "1" 27 .principal 10000 (some "Т2")] = .ok (40000,0,0) ∧
    amounts [row "1" 27 .principal 30000 none] = .error .reimbursement ∧
    amounts [row "1" 27 .principal 60000 none] = .ok (0,40000,0) ∧
    amounts [row "1" 27 .surety 20000 (some "Т2"),row "2" 27 .principal 15000 none] =
      .ok (25000,15000,0) ∧
    amounts [row "2" 27 .principal 15000 none,row "1" 27 .surety 20000 (some "Т2")] =
      .ok (25000,15000,0) ∧
    amounts [row "1" 24 .principal 40000] = .error .reimbursement := by
  repeat' first | apply And.intro | rfl

example :
    let creditedEarly := {dispute with restored := [("1",cover .principal .capital 27 25000)]}
    let paidInParts := {paid with caseData := {paid.caseData with receipts := [receipt 25 10000,receipt 29 90000]}}
    let beforeSecond := {dispute with restored := [("1",cover .guarantor .capital 27 50000)]}
    check settled creditedEarly = .error .doubleRecovery ∧
    check settled {dispute with restored := [(direct.1,cover .guarantor .capital 28 30000)]} =
      .error .doubleRecovery ∧
    balances paidInParts mandate beforeSecond (t 32 18) = .error .doubleRecovery ∧
    ((assess paid mandate {dispute with restored := [("1",cover .guarantor .capital 27 100000)]}
      (t 32 18)).map fun a => (a.bankCapitalCeiling,a.bankBalance,a.principalBalance)) =
      .ok (some 0,0,0) := by repeat' first | apply And.intro | rfl

example :
    let dueAnyway := {dispute with
      findings := [fact [falseCalculation] (some 100000)]
      expenses := [("экспертиза",forensic)]}
    let laterDoc := {claim.main with
      sent := t 26 8,delivery := .received (t 26 12),annexes := [⟨"пояснение",.original,some true,[]⟩]}
    let late := {paid with caseData := {paid.caseData with filings := some [{claim with additions := [laterDoc]}]}}
    let basis := Basis.unreliableAnnex 1 0
    let investigation := {forensic with incurred := t 26 16,cause := .attributable basis}
    let basedOnLater := {dispute with findings := [fact [basis]],expenses := [("экспертиза",investigation)]}
    check settled dueAnyway = .ok (1500,0,0) ∧
    balances late mandate basedOnLater (t 32 18) = .ok (1500,0,0) := ⟨rfl,rfl⟩

end Obligations.BeneficiaryLiabilityExamples
