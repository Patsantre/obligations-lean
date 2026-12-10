import Obligations.PerformanceActors
import Obligations.DamageExamples

namespace Obligations.PerformanceActorExamples
open PerformanceActors Damages Responsibility
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)
private def t (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day := 24) : Evidence := .decided true (t day)
private def no : Evidence := .decided false (t 24)
private def sale : Sale String String := ⟨"продавец","покупатель","партия приборов",10000⟩
private def saleRef : Ref String String := ⟨"поставка","передача","разбиты при отгрузке",
  sale.delivery.debtor,sale.delivery.creditor,t 21⟩
private def row (r : Ref String String) (id who : String) (role : Role) : Conduct String String := {
  ref := r,id,performer := who,when := t 21 0,
  service := {contract := r.contract,duty := r.duty,debtor := r.debtor,performer := who,role,starts := t 1,established := yes},
  inPerformance := yes,causedBreach := yes}
private def loader := row saleRef "погрузка" "грузчик" .employee
private def driver := row saleRef "крепление" "водитель" .employee
private def facts (r : Ref String String) : Responsibility.Case String String :=
  ⟨r,fun _ => {wrongful := yes,inBusiness := yes},some (t 28)⟩
private def goods : File String String := {
  ref := saleRef,market := {place := "Тула",currency := "рубль"},completeThrough := t 29,
  heads := [⟨"устранение повреждения",t 22,yes,.actual (.established 4000 (t 24))⟩],
  receipts := [⟨saleRef,"перевод", "рубль",t 25,t 25,.paidDamages,1000⟩]}
private def right (original : Ref String String) (xs : List (Conduct String String)) (f : File String String) :=
  (awardAgainst original xs (facts f.ref) f (t 28) (t 29) Prod.mk).map (·.damagesDuty)
private def duty (r : Ref String String) (n : Nat) := Money.paymentDuty r.debtor r.creditor (Prod.mk "рубль") n
private def byLoader := {saleRef with debtor := loader.performer}
private def check (x : Conduct String String) := x.resolve (t 28) (t 29)
example :
    check loader = .ok (some ⟨saleRef,.employee⟩) ∧
    right saleRef [loader] goods = .ok (duty saleRef 3000) ∧
    right saleRef [loader,driver,loader] goods = .ok (duty saleRef 3000) ∧
    right saleRef [loader,{loader with inPerformance := no}] goods = .error (.conflictingEntry loader.id) ∧
    right saleRef [{driver with causedBreach := .pending},loader] goods = .ok (duty saleRef 3000) ∧
    right saleRef [{driver with causedBreach := .pending}] goods = .error (.factNeeded driver.id) ∧
    right saleRef [loader] {goods with ref := byLoader} = .ok none ∧
    check {loader with inPerformance := no,causedBreach := .pending} = .ok none ∧
    check {loader with service := {loader.service with ends := some loader.when}} = .ok none ∧
    check {loader with service := {loader.service with duty := "содержание склада"}} = .ok none := by
  repeat' first | apply And.intro | rfl

private def work := DamageExamples.constructionLosses
private def sub := row work.ref "работа на секциях" "субподрядчик" (.thirdParty .existsButNotKnowable)
private def subRef := {work.ref with debtor := sub.performer}
private def law : DirectRule String String := ⟨"специальная норма в варианте казуса",work.ref,sub.performer,yes⟩
private def special := {sub with directRule := some law}
example :
    check sub = .ok (some ⟨work.ref,.entrusted⟩) ∧
    right work.ref [sub,sub] work = .ok (duty work.ref 1900) ∧
    right work.ref [sub] {work with ref := subRef} = .ok none ∧
    check special = .ok (some ⟨subRef,.directByLaw law.provision⟩) ∧
    right work.ref [special] work = .ok none ∧
    right work.ref [special] {work with ref := subRef} = .ok (duty subRef 1900) ∧
    check {special with directRule := some {law with applies := no}} = .ok (some ⟨work.ref,.entrusted⟩) ∧
    check {special with directRule := some {law with applies := .pending}} = .error (.factNeeded law.provision) ∧
    check {special with directRule := some {law with performer := "другое лицо"}} = .error .scope := by
  repeat' first | apply And.intro | rfl

-- Один случай из главы 2 проходит по обоим путям квалификации.
private def outside : DefectiveDelivery.DeliveryCase sale :=
  ⟨"сторонний поставщик",by decide,by decide,.absent,false,18,21,true,true⟩
private def provided := {row saleRef "передача" outside.performer (.thirdParty outside.entrustment) with
  defectiveNonmoneyProvided := yes}
example :
    (check provided).toOption.join.map (fun a => a.claim.debtor) = outside.forDefect ∧
    check {provided with defectiveNonmoneyProvided := no} = .ok none ∧
    outside.forOwnDelay = some sale.seller ∧
    right saleRef [provided] goods = .ok none := by repeat' first | apply And.intro | rfl

-- Абзац 2 п. 1 ст. 872, действующая редакция. Документы и прочие условия
-- аккредитива соблюдены. Рассматривается требование получателя о возмещении
-- отдельной доказанной потери к исполняющему банку после оценки суда.
private def credit : Ref String String :=
  ⟨"аккредитив","выплата","необоснованный отказ","банк-эмитент","получатель",t 21⟩
private def bank := row credit "отказ в выплате" "исполняющий банк" (.thirdParty .creditorKnewOrShouldKnow)
private def bankRule : DirectRule String String :=
  ⟨"абз. 2 п. 1 ст. 872 ГК РФ",credit,bank.performer,.decided true (t 27)⟩
private def bankAct := {bank with directRule := some bankRule}
private def bankRef := {credit with debtor := bank.performer}
private def bankLoss : File String String := {
  ref := bankRef,market := {place := "Тула",currency := "рубль"},completeThrough := t 29,
  heads := [⟨"расходы получателя",t 22,yes,.actual (.established 1500 (t 24))⟩],
  receipts := [⟨bankRef,"возмещение", "рубль",t 28,t 28,.paidDamages,500⟩]}
example :
    bankAct.resolve (t 25) (t 25) = .error (.factNeeded bankRule.provision) ∧
    check bankAct = .ok (some ⟨bankRef,.directByLaw bankRule.provision⟩) ∧
    right credit [bankAct] bankLoss = .ok (duty bankRef 1000) ∧
    right credit [{bank with directRule := some {bankRule with applies := no}}] bankLoss = .ok none := by
  repeat' first | apply And.intro | rfl

end Obligations.PerformanceActorExamples
