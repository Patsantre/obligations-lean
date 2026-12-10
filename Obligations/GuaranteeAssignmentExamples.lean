import Obligations.GuaranteeVariation

namespace Obligations.GuaranteeAssignmentExamples
open IndependentGuarantee Cession Variation

private def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
private def rub : Subject String := .money "RUB"
private def doc : Document String String := {
  id := "Г", issuerKind := .bank, writing := ⟨.paper,true,some "банк"⟩, issueDate := some 1
  principal := some "подрядчик", beneficiary := some "заказчик", guarantor := some "банк"
  secured := some "возврат аванса", subject := rub, quantity := some (.fixed 100000)
  validity := some ⟨.dispatch,.dated 20⟩, callEvent := some "аванс не возвращён"}
private def movement (old new : String) (d : Nat) (o := 3) : Move String String :=
  ⟨"возврат аванса","подрядчик",old,new,t d o⟩
private def first := movement "заказчик" "фонд" 6
private def deal : Deal String String := {
  id := "У1", instrument := "Г", fromParty := "заказчик", toParty := "фонд", conditionalOnPermission := true}
private def yes : Consent String String := ⟨"Г","У1","банк","заказчик","фонд",t 5⟩
private def enter (d : Deal String String) (day : Nat) : Delivered String String := ⟨t day 3,.assignment d⟩
private def file (clause : AssignmentClause) (d := deal) (moves := [first]) : File String String := {
  original := {doc with assignment := clause}, givenToPrincipal := t 2, caseData := {sentOn := some 2}
  mainHistory := {moves := moves,completeThrough := some (t 30)}, events := [enter d 6]}
private def snapshot (f : File String String) (day := 7) :=
  (f.stateAt (t day 9)).map fun s => (s.holderAt (t day 9),s.decisions.head?.map Prod.snd)
private def finding (party : String) (r : Finding) : Except Error (String × Option Decision) :=
  .ok (party,some (.assignment r))
private def q (id who : String) (day : Nat) (order := 1) (asked := 180000) : Presented String String :=
  ⟨⟨id,"Г",who,"банк",rub,"аванс не возвращён",asked,day⟩,order⟩
private def receipt (id who : String) (day sum : Nat) : Receipt String String :=
  ⟨"Г",id,"банк",who,rub,day,sum⟩
private def bank (who : String) (sum : Nat) := Money.paymentDuty "банк" who (Transfer.mk rub) sum
private def funded (f : File String String) (entries : List (Receipt String String)) :=
  {f with caseData := {f.caseData with receipts := entries}, withinDay := fun _ => some 7}

-- Основное требование может перейти, даже если условия передачи
-- прав по гарантии не выполнены. Само согласие банка не меняет текст.
example :
    let no := file .prohibited {deal with consent := some yes}
    let need := file .withConsent
    let allowed := file .withConsent {deal with consent := some yes}
    no.securedCreditor (t 5) = .ok "заказчик" ∧ no.securedCreditor (t 7) = .ok "фонд" ∧
    snapshot no = finding "заказчик" .noClause ∧ snapshot need = finding "заказчик" .needsConsent ∧
    snapshot allowed = finding "фонд" .transferred ∧
    snapshot (file .withoutConsent) = finding "фонд" .transferred ∧
    snapshot (file .withConsent {deal with conditionalOnPermission := false}) =
      .error (.assignment .contestedEffect) := by repeat' first | apply And.intro | rfl

example :
    let check := fun (consent : Consent String String) => snapshot (file .withConsent {deal with consent := some consent})
    check {yes with guarantor := "другой банк"} = finding "заказчик" .needsConsent ∧
    check {yes with instrument := "Г2"} = finding "заказчик" .needsConsent ∧
    check {yes with toParty := "иной фонд"} = finding "заказчик" .needsConsent ∧
    check {yes with deal := "У2"} = finding "заказчик" .needsConsent ∧
    check {yes with effective := t 6 4} = finding "заказчик" .needsConsent ∧
    check {yes with effective := t 6 2} = finding "фонд" .transferred := by repeat' first | apply And.intro | rfl

example :
    let test := fun ms => snapshot (file .withoutConsent deal ms)
    let stayed := finding "заказчик" .isolated
    test [] = stayed ∧ test [{first with right := "иной долг"}] = stayed ∧
    test [{first with debtor := "иной должник"}] = stayed ∧
    test [{first with toParty := "фактор"}] = stayed ∧
    test [{first with effective := t 6 2}] = stayed ∧ test [{first with effective := t 6 4}] = stayed ∧
    snapshot (file .withConsent {deal with consent := some yes} []) = stayed ∧
    test [first,first] = .error (.assignment .inconsistentMainHistory) ∧
    snapshot {file .withoutConsent with mainHistory := {moves := [],completeThrough := some (t 6 2)}} =
      .error (.assignment .incompleteMainHistory) := by repeat' first | apply And.intro | rfl

private def before := q "раннее" "заказчик" 3 1 60000
private def afterTransfer := q "новое" "фонд" 8
private def scenario := funded (file .withoutConsent) [receipt "раннее" "заказчик" 4 20000]

private def afterOffset : Option (File String String) := do
  let f := file .withoutConsent
  let s ← (f.stateAt (t 5)).toOption
  let counter : Independence.Active String String :=
    ⟨"К","банк","заказчик","RUB",2,3,20000,none,[]⟩
  let notice : Independence.Declaration String String :=
    ⟨"З","Г","раннее","К","банк","заказчик",20000,4,.received 4⟩
  let offset : Independence.Offset String String := ⟨counter,notice,3,none,false⟩
  let posted ← (offset.caseAt s.initial f.caseData before.demand 5).toOption
  return {f with caseData := posted, withinDay := fun _ => some 7}

example :
    (afterOffset.map fun f => f.claim afterTransfer (t 10)) = some (.ok (bank "фонд" 80000)) ∧
    (afterOffset.map fun f => f.claim before (t 10)) = some (.ok (bank "фонд" 40000)) := ⟨rfl,rfl⟩

-- Расчёт капитала использует график из главы об обеспечении. Смена
-- кредитора сохраняет должника, предмет и остаток конкретного долга.
example :
    let underlying : Security.Installments String String :=
      ⟨"возврат аванса","подрядчик","заказчик",1,100000,[⟨7,100000⟩],by decide,[⟨5,40000⟩]⟩
    let due := (underlying.position 9).claim (Transfer.mk rub)
    let no := file .prohibited
    no.securedClaim underlying.id due (t 9) = .ok (Money.paymentDuty "подрядчик" "фонд" (Transfer.mk rub) 60000) ∧
    no.claim (q "новое" "фонд" 8) (t 9) = .ok none ∧
    scenario.securedClaim underlying.id due (t 9) = .ok (Money.paymentDuty "подрядчик" "фонд" (Transfer.mk rub) 60000) ∧
    scenario.claim afterTransfer (t 9) = .ok (bank "фонд" 80000) ∧
    scenario.securedClaim "другой долг" due (t 9) = .error (.source .differentInstrument) := by
  repeat' first | apply And.intro | rfl

-- Фонд приобретает остаток уже предъявленного требования и может
-- предъявить собственное требование в пределах оставшегося общего лимита.
example :
    scenario.claim before (t 5) = .ok (bank "заказчик" 40000) ∧
    scenario.claim before (t 9) = .ok (bank "фонд" 40000) ∧
    scenario.claim afterTransfer (t 9) = .ok (bank "фонд" 80000) ∧
    scenario.claim (q "чужое" "фонд" 5) (t 10) = .ok none ∧
    scenario.claim (q "старое имя" "заказчик" 8) (t 10) = .ok none ∧
    scenario.claim (q "до" "заказчик" 6 2) (t 7) = .ok (bank "фонд" 80000) ∧
    scenario.claim (q "после" "фонд" 6 4) (t 7) = .ok (bank "фонд" 80000) ∧
    scenario.claim (q "тот же момент" "фонд" 6 3) (t 7) = .error .collision := by
  repeat' first | apply And.intro | rfl

example :
    let second := {deal with id := "У2", fromParty := "фонд", toParty := "фактор"}
    let f := {scenario with
      events := [enter deal 6,enter second 12]
      mainHistory := {moves := [first,movement "фонд" "фактор" 12],completeThrough := some (t 30)}}
    let f := funded f [receipt "раннее" "заказчик" 4 20000,receipt "новое" "фонд" 10 30000]
    f.securedCreditor (t 14) = .ok "фактор" ∧
    f.claim (q "дальше" "фактор" 14) (t 15) = .ok (bank "фактор" 50000) ∧
    f.claim afterTransfer (t 15) = .ok (bank "фактор" 50000) ∧
    f.claim (q "старый фонд" "фонд" 14) (t 15) = .ok none ∧
    snapshot {f with events := [enter deal 6,enter {second with fromParty := "заказчик"} 12]} 15 =
      finding "фонд" .wrongTransferor := by repeat' first | apply And.intro | rfl

private def raiseNotice (recipient : String) : Delivered String String :=
  ⟨t 9 1,.notice ⟨"П",.amount (.fixed 150000),⟨"Г","банк",recipient,t 9,.paper,none,true,true⟩,
    .joint,.laterDemands⟩⟩
private def respond (signer : String) : Delivered String String :=
  ⟨t 10 2,.assent ⟨"П",.beneficiary,⟨"Г",signer,"банк",t 10,.paper,none,true,true⟩,true,false⟩⟩
private def revised (who : String) := {scenario with events := [enter deal 6,raiseNotice who,respond who]}
private def late := q "после повышения" "фонд" 11
private def finalCase := funded (revised "фонд")
  [receipt "раннее" "заказчик" 4 20000,receipt "после повышения" "фонд" 12 110000]

example :
    let m : Recourse String String := {demands := [before,late]}
    (revised "заказчик").claim late (t 11 8) = .ok (bank "фонд" 80000) ∧
    (revised "фонд").claim late (t 11 8) = .ok (bank "фонд" 130000) ∧
    finalCase.claim late (t 13) = .ok (bank "фонд" 20000) ∧
    (finalCase.recovery m (t 14)).map (fun r => r.regular) = .ok 100000 := by
  repeat' first | apply And.intro | rfl

-- Запись о платеже прежнему кредитору после перехода требует
-- установить его погашающий эффект. Ранний платёж уже проверен.
example :
    let oldPayment := receipt "раннее" "заказчик" 8 10000
    let f := funded scenario [receipt "раннее" "заказчик" 4 20000,oldPayment]
    f.claim afterTransfer (t 9) = .error .formerRecipient ∧
    ({f with paidFormer := fun _ => some true}).claim afterTransfer (t 9) = .ok (bank "фонд" 70000) ∧
    ({f with paidFormer := fun _ => some false}).claim afterTransfer (t 9) = .ok (bank "фонд" 80000) ∧
    (funded (file .withoutConsent) [receipt "раннее" "заказчик" 4 100000]).claim afterTransfer (t 9) =
      .ok none := by repeat' first | apply And.intro | rfl

-- По ст. 371 стороны изменили саму оговорку. При последующей уступке
-- проверяется редакция, действующая в момент перехода права.
example :
    let f := file .prohibited
    let m := fun sender recipient day =>
      (⟨"Г",sender,recipient,t day,.paper,none,true,true⟩ : Message String String)
    let proposal : Delivered String String :=
      ⟨t 3 1,.notice ⟨"условие",.assignment .withoutConsent,m "банк" "заказчик" 3,.joint,.needsInterpretation⟩⟩
    let approve : Delivered String String :=
      ⟨t 5 1,.assent ⟨"условие",.beneficiary,m "заказчик" "банк" 5,true,false⟩⟩
    let both := {f with events := [proposal,approve,enter deal 6]}
    snapshot {f with events := [proposal,enter deal 6]} = finding "заказчик" .noClause ∧
    snapshot both = finding "фонд" .transferred ∧
    both.claim before (t 9) = .ok (bank "фонд" 60000) := by repeat' first | apply And.intro | rfl

end Obligations.GuaranteeAssignmentExamples
