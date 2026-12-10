import Obligations.Liquidation

namespace Obligations.LiquidationExamples
open Discharge Liquidation
open ClaimTransfer.Statutory (Evidence)
private def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
private def yes (day := 1) := Evidence.decided true (t day)
private def no := Evidence.decided false (t 1)
private def org := "организация"
private def r : Registry String := ⟨org,"запись ЕГРЮЛ",t 12 2,.liquidation,yes 13,yes⟩
private def debt : Key String := ⟨"заём","возврат",org,"банк"⟩
private def b : Book String String :=
  let ref := Damages.Ref.mk debt.contract debt.duty "просрочка" org debt.creditor (t 6)
  {duties := [⟨{schedule := ⟨ref,t 1,100000,[⟨t 6,100000⟩],[⟨t 9,20000⟩],t 40⟩},true⟩]}
private def owes (event : Registry String) (cut : Surety.Moment) := do
  let result ← event.ordinaryDebt debt b yes cut (t 30)
  (result.remaining debt cut (t 30)).mapError Issue.book
example : owes {r with kind := .windingUp} (t 15) = .ok 80000 ∧ owes r (t 12 1) = .ok 80000 ∧
    owes r (t 12 2) = .ok 0 ∧ owes {r with kind := .inactiveExclusion} (t 13) = .ok 0 ∧
    owes {r with kind := .reorganization} (t 15) = .ok 80000 ∧
    owes {r with kind := .inactiveExclusion,ordinaryExclusion := no} (t 15) = .error .specialRule := by
  repeat' first | apply And.intro | rfl

private def surety : Surety.RecoveryFile String String := {
  loan := ⟨debt.duty,org,debt.creditor,1,100000,[⟨5,100000⟩],by decide,[]⟩,
  terms := {id := "поручительство",debtor := org,creditor := debt.creditor,surety := "поручитель",
            formation := .writtenAgreement,scope := .specified debt.duty,effectiveFrom := 1,totalPaymentLimit := some 50000},
  journal := [⟨debt.duty,9,.principal,20000,none⟩]}
private def filing : Surety.Filing String String :=
  ⟨debt.duty,surety.terms.id,debt.creditor,surety.terms.surety,t 12 1,.court,50000⟩
private def secure (filings : List (Surety.Filing String String)) :=
  (r.guarantee surety filings (t 13) (t 30)).map (fun x => (x.onDebtor,x.onSurety))
example : secure [filing] = .ok (none,some ⟨"поручитель","банк",.perform 50000⟩) ∧
    secure [{filing with atTime := t 12 3}] = .ok (none,none) ∧
    secure [] = .ok (none,none) := ⟨rfl,rfl,rfl⟩

private def award : MaintenancePayments.Award String := {
  payer := org,recipient := "потерпевшая",purpose := .injuryToLifeOrHealth,initialAmount := 12000,
  first := {dueDay := 8,method := .specialStatute ⟨1,1,by decide,by decide⟩},
  second := {dueDay := 20,method := .specialStatute ⟨1,1,by decide,by decide⟩},successive := by decide}
private def plan : PaymentPlan String := {
  originalPayer := org,beneficiary := award.recipient,successor := "фонд",source := .statute "применимый закон",
  applies := yes,coversArrears := yes,capitalized := 240000,transferredOn := some (t 11,yes 11)}
private def payment (payer : String) (day amount : Nat) : Paid String String String :=
  ⟨payer,award.recipient,⟨⟨"банк А","банк Б","Москва",some day,some day⟩,amount,.absent⟩,10⟩
private def health (p : PaymentPlan String) (cut : Nat) (rows := [payment org 9 4000,payment "фонд" 21 7000]) := do
  let x ← r.health p award rows (t cut 24) (t 30)
  return (x.payer,x.reserveTransferred,x.due)
example : health plan 11 = .ok (org,240000,8000) ∧ health plan 12 = .ok ("фонд",240000,8000) ∧
    health plan 21 = .ok ("фонд",240000,13000) ∧
    health {plan with transferredOn := none} 21 = .ok ("фонд",0,13000) ∧
    health {plan with source := .contract "договор"} 21 = .error .specialRule ∧
    health plan 21 [payment org 21 7000] = .error .scope := by
  repeat' first | apply And.intro | rfl

private def rub := Setoff.Subject.money "рубль"
private def endpoint : Key String := ⟨"подряд","цена","заказчик",org⟩
private def receive (id who : String) (day amount : Nat) :
    ClaimTransfer.Entry String (ClaimTransfer.Posting String String Setoff.Subject) :=
  ⟨endpoint.duty,id,t day,.pay ⟨endpoint.debtor,who,rub,amount,false⟩⟩
private def asset : ClaimTransfer.Principal String := {
  contract := endpoint.contract,dueDay := 4,chain := {base := {
    claim := ⟨endpoint.duty,endpoint.debtor,org,rub,120000,true,.ordinary⟩,opening := t 1,completeThrough := t 50,
    proposal := {id := "уступка",move := ⟨endpoint.duty,endpoint.debtor,org,"инвестор",t 8⟩,route := .agreement true true},
    scope := {principal := .amount 60000},
    payments := [receive "до уступки" org 5 20000,receive "платёж инвестору" "инвестор" 14 10000]}}}
private def procedure : Procedure String := {
  target := endpoint,applicant := "участник",standing := yes,filed := t 15,fileBy := t 1838,
  resources := yes,distributable := yes,appointed := some ("управляющий",t 16,yes 16),
  allocated := some ("участник",t 18,yes 18)}
private def position (p : Option (Procedure String)) (day : Nat) := do
  let x ← r.creditors asset p [⟨endpoint.duty,"уплачено участнику",t 21,("участник",10000)⟩] (t day) (t 30)
  let claims := x.claims.map (fun (o : Obligation String Nat) => (o.creditor,o.content))
  return (claims,x.undistributed,x.procedure)

example : position none 11 = .ok ([("инвестор",.perform 60000),(org,.perform 40000)],0,.unallocated) ∧
    position none 14 = .ok ([("инвестор",.perform 50000)],40000,.unallocated) ∧
    position (some procedure) 16 = .ok ([("инвестор",.perform 50000)],40000,.managed "управляющий") ∧
    position (some procedure) 21 =
      .ok ([("инвестор",.perform 50000),("участник",.perform 30000)],0,.allocated "участник") ∧
    position (some {procedure with resources := no}) 17 = .ok ([("инвестор",.perform 50000)],40000,.filed) := by
  repeat' first | apply And.intro | rfl

private def inherited : StatutoryDebt.Case String String String := {
  ref := ⟨debt.contract,debt.duty,r.id,org,debt.creditor,r.when⟩,
  debt := {contract := debt.contract,claim := ⟨debt.duty,org,debt.creditor,"RUB",100000,true,.ordinary⟩,
           exercise := {maturity := .fixed ⟨5,5,by decide⟩},time := t 1,through := t 40},
  ground := .otherLaw "основание рассчитывается ниже" .pending "фонд",establishedThrough := t 40,
  journal := [⟨debt.duty,"старый должник",t 9,.external ⟨org,debt.creditor,"RUB",20000,.principal⟩⟩,
              ⟨debt.duty,"новый должник",t 18,.external ⟨"специальный плательщик",debt.creditor,"RUB",30000,.principal⟩⟩]}
private def special (src : Discharge.Source String) :=
  (r.specialDebtor inherited src yes "специальный плательщик" (t 20) (t 30) (fun _ n => n)).map (·.claims)
example : special (.legalAct "специальный правовой акт") =
    .ok [⟨"специальный плательщик",debt.creditor,.perform 50000⟩] ∧
    special (.contract "условие") = .error .specialRule := ⟨rfl,rfl⟩

end Obligations.LiquidationExamples
