import Obligations.DebtAssumptionExamples
import Obligations.AssumedSecurity
import Obligations.GuaranteeIndependence
import Obligations.PublicAct
import Obligations.Impossibility
import Obligations.SuretyLifecycle

namespace Obligations.Audit.SecurityTransitions
open IndependentGuarantee
private def t (d : Nat) (o := 18) : Surety.Moment := ⟨d,o⟩

private def guarantee (key principal beneficiary : String) : Terms String String := {
  id := "гарантия", kind := .bankGuarantee, issued := 1, guarantor := "банк-гарант",
  secured := key, principal, beneficiary, subject := .money "RUB", quantity := .fixed 100,
  validity := ⟨.dispatch,.dated 30⟩, callEvent := "неисполнение" }
private def demand (g : Terms String String) : Demand String String :=
  ⟨"предъявление",g.id,g.beneficiary,g.guarantor,g.subject,g.callEvent,100,20⟩
private def guaranteeClaim (g : Terms String String) (abuse := false) :=
  let findings : List (AbuseFinding String String) := if abuse then
    [⟨g.id,(demand g).id,g.beneficiary,g.guarantor,21⟩] else []
  g.claim {sentOn := some 2, abuseFindings := findings} (demand g) 21
private def bankClaim (g : Terms String String) :=
  Money.paymentDuty g.guarantor g.beneficiary (Transfer.mk g.subject) 100

section
open DebtAssumption
private def replaced := DebtAssumptionExamples.automobileAssumption .release
private def joint := DebtAssumptionExamples.automobileAssumption .ordinary
private def parties := replaced.agreement.ref
private def security (method : Security.Method) : SecurityFile String String := {
  ref := parties, id := if method == .surety then "поручительство" else "гарантия",
  provider := if method == .surety then "поручитель" else "банк-гарант", asset := none,
  instrument := ⟨parties.debt,method,true,none,false,true⟩, validFrom := t 5,
  suretyNotice := some ⟨15,19,by decide⟩ }
private def approved (day : Nat) : SecurityFile String String :=
  let s := security .surety
  {s with permissions := [⟨s.id,parties,s.provider,parties.creditor,some [parties.incoming],t day,t day,false⟩]}
private def suretyTerms : Surety.Terms String String := {
  id := "поручительство",debtor := parties.original,creditor := parties.creditor,surety := "поручитель",
  formation := .writtenAgreement,scope := .specified parties.debt,effectiveFrom := 5,totalPaymentLimit := some 2500}
private def suretyClaim (s : SecurityFile String String) :=
  replaced.thirdSurety s suretyTerms 0 (t 21) (t 25)
private def cover (f : File String String String) (s : SecurityFile String String) (day : Nat) :=
  (f.securityAt s (t day) (t 25)).map Cover.status
private def autoGuarantee := guarantee parties.debt parties.original parties.creditor

/-- По одному переводу долга проверяются покрытие поручительства, реально
взыскиваемая сумма, отсылка к тексту гарантии и сумма по этому тексту. -/
theorem securitiesOnSameAssumption :
    cover replaced (security .surety) 18 = .ok .awaitingSurety ∧
    cover replaced (security .surety) 21 = .ok .ended ∧
    cover replaced (approved 18) 21 = .ok .incoming ∧
    cover joint (security .surety) 21 = .ok .original ∧
    suretyClaim (security .surety) = .ok none ∧
    suretyClaim (approved 18) = .ok (Money.paymentDuty "поручитель" parties.creditor id 2500) ∧
    suretyClaim (approved 20) = .ok none ∧
    cover replaced (security .independentGuarantee) 21 = .ok .independentTerms ∧
    guaranteeClaim autoGuarantee = .ok (bankClaim autoGuarantee) ∧
    guaranteeClaim autoGuarantee true = .ok none := by
  repeat' first | apply And.intro | rfl
end

section
open Surety Change Deadline Lifecycle
private def date (n : Nat) (h : 0 < n ∧ n ≤ 31 := by decide) : Date :=
  ⟨1,1,n,by exact ⟨by decide,by decide,by decide,h⟩⟩
private def opened := date 1
private def due := date 5
private def loan : Loan String String := {
  key := "заём", originalDebtor := "заёмщик", creditor := "кредитор",
  terms := {
    id := "поручительство", debtor := "заёмщик",creditor := "кредитор",surety := "поручитель",
    formation := .writtenAgreement,scope := .specified "заём",effectiveFrom := opened.serial },
  opened, signed := opened,
  tranches := [⟨1,⟨100,0,.fixed due⟩,none,none,opened.serial⟩], ledger := [] }
private def offer (who : String) (amount : Nat) : Change.Refusal String :=
  ⟨who,"кредитор",due.serial,due.serial,.money amount 100,true,none⟩
private def totals (l : Loan String String) :=
  (l.claims (due.serial + 1)).map fun p => (p.onDebtor,p.onSurety)
private def mainDuty := Money.paymentDuty "заёмщик" "кредитор" id 100
private def otherDuty := Money.paymentDuty "поручитель" "кредитор" id 100

/-- Отказ принять предложенное исполнение не равен оплате или
прекращению самого долга. -/
theorem refusalAndDischarge :
    totals loan = .ok (mainDuty,otherDuty) ∧
    totals {loan with refusals := [offer "заёмщик" 100]} = .ok (mainDuty,none) ∧
    totals {loan with refusals := [offer "поручитель" 100]} = .ok (mainDuty,none) ∧
    totals {loan with refusals := [offer "заёмщик" 90]} = .ok (mainDuty,otherDuty) ∧
    totals {loan with endEvent := .debtDischarged due.serial} = .ok (none,none) := by
  repeat' first | apply And.intro | rfl
end

section
open Discharge PublicAct
open ClaimTransfer.Statutory (Evidence)
private def yes := Evidence.decided true (t 1)
private def no := Evidence.decided false (t 1)
private def goods : PublicAct.Key String := ⟨"поставка","отгрузка","поставщик","покупатель"⟩
private def duty : Discharge.Duty String String :=
  let ref := Damages.Ref.mk goods.contract goods.duty "нарушение" goods.debtor goods.creditor (t 9)
  ⟨{schedule := ⟨ref,t 1,10,[⟨t 9,10⟩],[],t 40⟩},true⟩
private def ban : Ban String := {
  id := "запрет вывоза",issuer := ⟨.state,"орган экспортного контроля","РФ"⟩,
  target := goods,issued := t 7,starts := t 10,binding := yes,prevents := yes,
  legalAlternative := no,causedByDebtorWrong := no,agreementExcludesRevival := no,natureExcludesRevival := no}
private def supplyState (act : Ban String) := do
  let state ← project {duties := [duty]} [act] (t 21) (t 25)
  let balance ← state.legal.remaining goods state.cut state.asOf
  return (balance,state.assessments.lookup act.id)
private def supplyGuarantee := guarantee goods.duty goods.debtor goods.creditor
private def courtRestriction : Ban String := {ban with
  id := "временный запрет взыскания",issuer := ⟨.state,"суд","РФ"⟩,prevents := no}
private def destruction : Impossibility.Loss String := {
  id := "гибель партии",target := goods,when := t 7,occurred := yes,
  means := ⟨no,no,yes⟩,debtorRisk := .assessed no,otherCreditorRisk := no,creditorCausedByFault := no}
private def physical (loss : Impossibility.Loss String) := do
  let result ← loss.apply {duties := [duty]} (t 21) (t 25)
  return (result.status, ← result.book.remaining goods result.cut result.asOf)

/-- Запрет относится только к поставке. Письменное требование по
фиксированной гарантии рассматривается по условиям самой гарантии. -/
theorem publicActAndIndependentPromise :
    supplyState ban = .ok (0,some .extinguished) ∧
    supplyState {ban with legalAlternative := yes} = .ok (10,some .unaffected) ∧
    physical destruction = .ok (.extinguished,0) ∧
    physical {destruction with means := ⟨yes,no,yes⟩} = .ok (.stillPossible,10) ∧
    guaranteeClaim supplyGuarantee = .ok (bankClaim supplyGuarantee) ∧
    guaranteeClaim supplyGuarantee true = .ok none := by
  repeat' first | apply And.intro | rfl

/-- Судебный запрет взыскания допускает добровольную поставку. В другом
деле вступивший в силу отказ относится только к индивидуальному требованию. -/
theorem scopeOfCourtIntervention :
    let g := supplyGuarantee
    let q := demand g
    let finding : AbuseFinding String String := ⟨g.id,q.id,g.beneficiary,g.guarantor,21⟩
    let f : Case String String := {sentOn := some 2, abuseFindings := [finding]}
    supplyState courtRestriction = .ok (10,some .unaffected) ∧
    g.claim f q 20 = .ok (bankClaim g) ∧
    g.claim f q 21 = .ok none ∧
    g.claim f {q with id := "другое предъявление"} 21 = .ok (bankClaim g) := by
  repeat' first | apply And.intro | rfl
end
end Obligations.Audit.SecurityTransitions
