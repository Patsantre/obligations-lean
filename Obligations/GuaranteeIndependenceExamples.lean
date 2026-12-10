import Obligations.GuaranteeIndependence

namespace Obligations.GuaranteeIndependenceExamples
open IndependentGuarantee Independence

private abbrev G := Terms String String
private abbrev C := Case String String
private def rub : Subject String := .money "RUB"
private def doc : Document String String := {
  id := "Г", issuerKind := .bank, writing := ⟨.paper,true,some "банк"⟩, issueDate := some 1
  principal := some "подрядчик", beneficiary := some "заказчик", guarantor := some "банк", secured := some "подряд"
  subject := rub, quantity := some (.fixed 100000), validity := some ⟨.dispatch,.dated 20⟩
  callEvent := some "невозврат аванса", relatedAgreements := ["подряд","выдача"]}
private def g : G := {
  id := "Г", kind := .bankGuarantee, issued := 1, principal := "подрядчик", beneficiary := "заказчик"
  guarantor := "банк", secured := "подряд", subject := rub, quantity := .fixed 100000
  validity := ⟨.dispatch,.dated 20⟩, callEvent := "невозврат аванса", relatedAgreements := ["подряд","выдача"]}
private def q : Demand String String :=
  ⟨"Т1","Г","заказчик","банк",rub,"невозврат аванса",100000,8⟩
private def c : C := {sentOn := some 2}
private def money (debtor creditor : String) (n : Nat) := Money.paymentDuty debtor creditor (Transfer.mk rub) n
private def bank := money "банк" "заказчик"
private def provider := money "подрядчик" "заказчик"
private def fee := money "подрядчик" "банк"

private def work : Supply String String Nat := {
  contract := "подряд", currency := "RUB", sale := ⟨"подрядчик","заказчик",10,10000,by decide,by decide,id,id⟩
  journal := [⟨.customer,3,100000⟩,⟨.provider,6,4⟩], completeThrough := 40}
private def fees : Security.Installments String String :=
  ⟨"выдача","подрядчик","банк",1,6000,[⟨5,3000⟩,⟨9,3000⟩],by decide,[⟨6,2000⟩]⟩
private def readPositions (terms : G) (caseFile : C) (refund : RefundStatus)
    (f := fees) (w := work) (day := 12) :=
  (positions terms caseFile q w (fun _ => none) refund f "RUB" day).map fun r =>
    (r.onPrincipalForAdvance,r.onPrincipalForFees,r.onGuarantor)

-- Взыскание аванса с подрядчика допускается при установленных основаниях.
-- Банк имеет собственное требование на неоплаченную комиссию.
example :
    readPositions g c (.dueFrom 8) = .ok (.ok (provider 60000),fee 4000,.ok (bank 100000)) ∧
    readPositions g c .unresolved = .ok (.error .underlyingAssessment,fee 4000,.ok (bank 100000)) ∧
    readPositions g c .notPresentlyPayable = .ok (.ok none,fee 4000,.ok (bank 100000)) ∧
    readPositions g c .notPresentlyPayable {fees with payments := [⟨6,6000⟩]} =
      .ok (.ok none,none,.ok (bank 100000)) ∧
    readPositions g c (.dueFrom 8) fees {work with completeThrough := 7} =
      .ok (.error .undeterminedQuantity,fee 4000,.ok (bank 100000)) := by
  repeat' first | apply And.intro | rfl

private def contractDocs : DocumentsDue := ⟨5,.undelivered,some 12⟩
private def facts (r : DocumentsDue) : C :=
  {c with satisfies := fun demand day key =>
    if demand.id = "Т1" && key = "документация вовремя" then r.timely day else none}
private def conditional := {g with requiredFacts := ["документация вовремя"]}

example :
    let written := {doc with requiredFacts := ["документация вовремя"], assignedSetoff := .specified ["К"]}
    (written.review.map fun result => match result with
      | .independent t => (t.relatedAgreements,t.requiredFacts,t.assignedSetoff.permits "К")
      | .suretyRules _ => ([],[],false)) = .ok (["подряд","выдача"],["документация вовремя"],true) ∧
    g.claim (facts contractDocs) q 12 = .ok (bank 100000) ∧
    conditional.claim (facts contractDocs) q 12 = .ok none ∧
    conditional.claim (facts {contractDocs with completeThrough := none}) q 12 = .error .conditionEvidence ∧
    conditional.claim (facts {contractDocs with firstDelivery := .received 5}) q 12 = .ok (bank 100000) ∧
    conditional.claim (facts {contractDocs with firstDelivery := .received 6}) q 12 = .ok none ∧
    ({conditional with requiredFacts := ["иной факт","документация вовремя"]}).claim
      (facts contractDocs) q 12 = .ok none := by repeat' first | apply And.intro | rfl

example :
    let decision : AbuseFinding String String := ⟨"Г","Т1","заказчик","банк",16⟩
    let file := {c with abuseFindings := [decision]}
    g.claim file q 15 = .ok (bank 100000) ∧ g.claim file q 16 = .ok none ∧
    g.claim file {q with id := "Т2"} 16 = .ok (bank 100000) := ⟨rfl,rfl,rfl⟩

private def counter : Active String String :=
  ⟨"К","подрядчик","заказчик","RUB",1,6,40000,some ⟨"банк",9⟩,[⟨7,5000⟩]⟩
private def notice : Declaration String String :=
  ⟨"З1","Г","Т1","К","банк","заказчик",40000,12,.received 14⟩
private def z : Offset String String := ⟨counter,notice,10,none,false⟩
private def permitted := {g with assignedSetoff := .specified ["К"]}
private def pact : Permission String String := ⟨"Г","банк","заказчик",11,.anyFromPrincipal⟩
private def projection (n : Offset String String) (t : G) (file : C) (day : Nat) :=
  (n.accounts t file q day).map fun r =>
    (r.settlement.status,r.settlement.credits,r.onGuarantor,r.activeBalance,r.onBeneficiary)
private def active := money "заказчик" "банк"
private def paid (day qty : Nat) : Receipt String String := ⟨"Г","Т1","банк","заказчик",rub,day,qty⟩

example :
    projection z g c 14 = .ok (.barredBy370,[],bank 100000,35000,active 35000) ∧
    projection z permitted c 13 = .ok (.pending,[],bank 100000,35000,active 35000) ∧
    projection z permitted c 14 = .ok (.credited,[⟨10,35000⟩],bank 65000,0,none) ∧
    projection {z with agreement := some pact} g c 14 =
      .ok (.credited,[⟨11,35000⟩],bank 65000,0,none) ∧
    projection {z with agreement := some {pact with beneficiary := "подрядчик"}} g c 14 =
      .ok (.barredBy370,[],bank 100000,35000,active 35000) ∧
    projection {z with agreement := some {pact with effectiveOn := 13}} g c 14 =
      .ok (.barredBy370,[],bank 100000,35000,active 35000) ∧
    projection z {g with assignedSetoff := .specified ["другое"]} c 14 =
      .ok (.barredBy370,[],bank 100000,35000,active 35000) := by
  repeat' first | apply And.intro | rfl

-- Один и тот же зачёт попадает в общий предел следующих предъявлений.
example :
    let partNotice := {z with declaration := {notice with requested := 20000}}
    let file := {c with receipts := [paid 11 30000]}
    projection partNotice permitted file 14 = .ok (.credited,[⟨10,20000⟩],bank 50000,15000,active 15000) ∧
    ((partNotice.caseAt permitted file q 14).bind (fun posted =>
        (permitted.claim posted {q with id := "Т2", presentedOn := 14} 14).mapError AssessmentIssue.guarantee)) =
      .ok (bank 50000) ∧
    projection z permitted {c with receipts := [paid 11 90000]} 14 =
      .ok (.credited,[⟨10,10000⟩],none,25000,active 25000) := by
  repeat' first | apply And.intro | rfl

example :
    let later := {z with active := {counter with readyFrom := 18}}
    let own := {counter with originalCreditor := "банк", assignment := none}
    let other := {counter with originalCreditor := "другая компания"}
    (later.settle permitted c q 17) = .ok ⟨.pending,[]⟩ ∧
    (later.settle permitted c q 18) = .ok ⟨.credited,[⟨18,35000⟩]⟩ ∧
    ({z with active := own}).settle g c q 14 = .ok ⟨.credited,[⟨10,35000⟩]⟩ ∧
    ({z with active := other}).settle g c q 14 = .ok ⟨.credited,[⟨10,35000⟩]⟩ ∧
    ({z with otherwiseBarred := true, active := own}).settle g c q 14 = .ok ⟨.otherwiseBarred,[]⟩ ∧
    ({z with active := {counter with assignment := some ⟨"банк",13⟩}}).settle permitted c q 14 =
      .ok ⟨.notMutual,[]⟩ ∧
    ({z with active := {counter with currency := "EUR"}}).settle permitted c q 14 = .error .conversionRequired ∧
    ({z with declaration := {notice with delivery := .undelivered}}).settle permitted c q 18 = .ok ⟨.pending,[]⟩ ∧
    ({z with declaration := {notice with sender := "подрядчик"}}).settle permitted c q 14 =
      .ok ⟨.differentClaims,[]⟩ := by repeat' first | apply And.intro | rfl

example :
    let narrow := {permitted with requiredFacts := ["документация вовремя"]}
    let late := {counter with payments := ⟨13,25000⟩ :: counter.payments}
    let future := {counter with payments := ⟨17,25000⟩ :: counter.payments}
    (z.settle narrow (facts contractDocs) q 14) = .ok ⟨.noOutstandingAmount,[]⟩ ∧
    (z.settle narrow (facts {contractDocs with completeThrough := none}) q 14) = .error (.guarantee .conditionEvidence) ∧
    ({z with active := late}).settle permitted c q 14 = .ok ⟨.credited,[⟨10,10000⟩]⟩ ∧
    ({z with active := future}).settle permitted c q 14 = .ok ⟨.credited,[⟨10,35000⟩]⟩ ∧
    ({z with active := future}).settle permitted c q 17 = .error .competingPerformance := by
  repeat' first | apply And.intro | rfl

-- При твёрдом общем пределе с оговорённой прибавкой более раннее полное
-- погашение прекращает гарантию. Позднейший платёж в таком деле требует
-- выяснить, в счёт чего он был принят.
example :
    let step := {permitted with quantity := .fromDay 12 (.fixed 20000) (.fixed 100000)}
    (z.settle step c q 14) = .ok ⟨.credited,[⟨10,20000⟩]⟩ ∧
    (z.settle step {c with receipts := [paid 13 10000]} q 14) = .error .competingPerformance := ⟨rfl,rfl⟩

-- Повторный расчёт одного заявления возвращает ту же запись. Отдельное
-- заявление может израсходовать лишь оставшуюся часть встречного капитала.
example :
    let first := {z with declaration := {notice with requested := 20000}}
    let again := fun (posted : C) => first.caseAt permitted posted q 14
    let next := {z with declaration := {notice with id := "З2", madeOn := 15, delivery := .received 16}}
    let initial := first.caseAt permitted c q 14
    ((initial.bind again).map (fun p => p.offsets.map (fun e => e.receipt.quantity))) = .ok [20000] ∧
    (initial.bind (fun posted => projection first permitted posted 14)) =
      .ok (.credited,[⟨10,20000⟩],bank 80000,15000,active 15000) ∧
    (initial.bind (fun posted => projection next permitted posted 16)) =
      .ok (.credited,[⟨10,15000⟩],bank 65000,0,none) ∧
    (initial.bind (fun posted => (permitted.claim posted q 13).mapError AssessmentIssue.guarantee)) =
      .ok (bank 100000) ∧
    (initial.bind (fun posted => z.settle permitted posted q 14)) = .error .conflictingDeclaration ∧
    projection z permitted c 7 = .ok (.pending,[],none,35000,money "заказчик" "подрядчик" 35000) := by
  repeat' first | apply And.intro | rfl

end Obligations.GuaranteeIndependenceExamples
