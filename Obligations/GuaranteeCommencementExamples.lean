import Obligations.GuaranteeVariation

namespace Obligations.GuaranteeCommencementExamples
open IndependentGuarantee Commencement Variation
private def t (day order : Nat) : Moment := ⟨day,order⟩
private def atT (day order : Nat) := When.atMoment (t day order)
private def rub : Subject String := .money "RUB"
private def doc : Document String String := {
  id := "Г", issuerKind := .bank, writing := ⟨.electronic,true,some "банк"⟩, issueDate := some 2
  principal := some "поставщик", beneficiary := some "покупатель", guarantor := some "банк"
  secured := some "возврат аванса", subject := rub, quantity := some (.fixed 100000)
  validity := some ⟨.dispatch,.dated 30⟩, callEvent := some "непоставка"}
private def e (what : Action String) (fromP toP : String) (day hour : Nat) : Entry String String :=
  ⟨"Г",fromP,toP,t day hour,what,true⟩
private def signed := e .prepared "банк" "банк" 2 10
private def sent := e .dispatched "банк" "покупатель" 2 12
private def got := e .received "банк" "покупатель" 4 9
private def agreed := e (.acceptanceDelivered true) "покупатель" "банк" 5 11
private def history (entries : List (Entry String String)) : History String String :=
  {entries, completeThrough := some (.endOfDay 40)}
private def file (start : Start String) (h : History String String) (last := Expiry.dated 30) :
    File String String := {
  original := {doc with validity := some ⟨start,last⟩}
  caseData := {sentOn := none,issueHistory := some h}}
private def status (f : File String String) (whenAt : When) :=
  (f.opening whenAt).map fun o => o.map fun x => (x.released.bound,x.anchor)
private def began (sentDay sentOrder startDay startOrder : Nat) : Except Error (Option (Stamp × Stamp)) :=
  .ok (some (.exact (t sentDay sentOrder),.exact (t startDay startOrder)))
private def q (id : String) (day order : Nat) (claimant := "покупатель") : Presented String String :=
  ⟨⟨id,"Г",claimant,"банк",rub,"непоставка",100000,day⟩,order⟩
private def bank (who : String) (amount : Nat) := Money.paymentDuty "банк" who (Transfer.mk rub) amount
private def ask (f : File String String) (d : Presented String String) := f.claim d (t 33 18)
private def allEvents := history [agreed,got,signed,sent]

-- Подписание, отправка, доставка и акцепт. Предъявление до отправки
-- остаётся преждевременным и при последующей оценке дела.
example :
    let defaultFile := file .dispatch allEvents
    status defaultFile (atT 2 11) = .ok none ∧ status defaultFile (atT 2 12) = began 2 12 2 12 ∧
    status defaultFile (.endOfDay 3) = began 2 12 2 12 ∧
    status (file .dispatch (history [signed])) (.endOfDay 20) = .ok none ∧
    status (file .dispatch (history [sent])) (.endOfDay 20) = began 2 12 2 12 ∧
    ask defaultFile (q "до" 2 11) = .ok none ∧
    ask defaultFile (q "с открытия" 2 12) = .ok (bank "покупатель" 100000) ∧
    status (file .receipt allEvents) (atT 4 8) = .ok none ∧
    status (file .receipt allEvents) (atT 4 9) = began 2 12 4 9 ∧
    status (file .writtenAcceptance allEvents) (atT 5 10) = .ok none ∧
    status (file .writtenAcceptance allEvents) (atT 5 11) = began 2 12 5 11 := by
  repeat' first | apply And.intro | rfl

example :
    let forwarded := e .received "поставщик" "покупатель" 4 12
    let viaPrincipal := history [e .handedOver "банк" "поставщик" 2 14,forwarded]
    let direct := history [e .handedOver "банк" "покупатель" 2 14]
    let other := e .handedOver "банк" "представитель" 3 9
    status (file .dispatch viaPrincipal) (atT 2 14) = began 2 14 2 14 ∧
    status {file .dispatch (history [signed]) with givenToPrincipal := some (t 2 14)} (atT 2 14) =
      began 2 14 2 14 ∧
    status (file .receipt viaPrincipal) (atT 4 12) = began 2 14 4 12 ∧
    status (file .receipt direct) (atT 2 14) = began 2 14 2 14 ∧
    (file .receipt (history [got])).opening (atT 5 10) =
      .ok (some ⟨.byReceipt (.exact (t 4 9)),.exact (t 4 9)⟩) ∧
    (file .receipt {history [got] with completeThrough := some (atT 4 9)}).opening (atT 15 18) =
      .ok (some ⟨.byReceipt (.exact (t 4 9)),.exact (t 4 9)⟩) ∧
    status (file .dispatch (history [got])) (atT 5 10) = .error (.source (.commencement .releaseDateUnproved)) ∧
    status (file .dispatch (history [got,{sent with atTime := t 8 12}])) (atT 9 10) =
      .error (.source (.commencement .releaseDateUnproved)) ∧
    status (file .dispatch (history [other])) (.endOfDay 8) = .ok none ∧
    status (file .dispatch {history [other] with designated := ["представитель"]}) (.endOfDay 8) =
      began 3 9 3 9 ∧
    status (file .dispatch (history [{sent with document := "другая гарантия"},{sent with verified := false},
      {sent with sender := "покупатель"},{sent with recipient := "банк"}])) (.endOfDay 8) = .ok none ∧
    status (file .writtenAcceptance (history [sent,{agreed with action := .acceptanceDelivered false},
      {agreed with sender := "поставщик"},{agreed with recipient := "поставщик"}])) (.endOfDay 8) = .ok none := by
  repeat' first | apply And.intro | rfl

example :
    let f := file .dispatch allEvents
    let incomplete := file .dispatch {history [signed] with completeThrough := some (atT 2 11)}
    status incomplete (atT 2 11) = .ok none ∧
    status incomplete (atT 2 12) = .error (.source (.commencement .incomplete)) ∧
    status {f with caseData := {f.caseData with sentOn := some 3}} (.endOfDay 10) =
      .error (.source (.commencement .conflictingDispatch)) ∧
    status (file .dispatch (history [{sent with atTime := t 1 12}])) (.endOfDay 10) =
      .error (.source (.commencement .predatesDocument)) ∧
    status f (.undatedOrder 2) = .error (.source (.commencement .orderUnknown)) ∧
    status (file (.dated 7) allEvents) (atT 6 23) = .ok none ∧
    status (file (.dated 7) allEvents) (atT 7 0) = began 2 12 7 0 := by
  repeat' first | apply And.intro | rfl

private def payment := e (.performed "полный аванс") "покупатель" "поставщик" 6 14
private def condition (entries : List (Entry String String)) (due : Due) :=
  file (.beneficiaryPerformance "полный аванс")
    {history (sent :: entries) with performanceDue := fun key => if key = "полный аванс" then due else .unsettled}
    (.daysFromStart 7 (by decide))

-- Сумма полного аванса возникает из двух зачислений по той же поставке.
-- Время завершающего зачисления в его день установлено по выписке.
private def fundedBy (payments : ReciprocalPerformance.Journal) :=
  let sale : Sale String (String × Nat) := ⟨"поставщик","покупатель",("прибор",10),100000⟩
  let exchange := ReciprocalPerformance.Exchange.ofSale sale 10000 (by decide) (by decide) (by decide)
  let settled := ReciprocalPerformance.fullDay exchange payments .customer 30
  condition (settled.toList.map (fun day => {payment with atTime := t day 14})) (.contractual (t 8 16))

example :
    let first : ReciprocalPerformance.Journal := [⟨.customer,3,40000⟩]
    status (fundedBy first) (atT 6 18) = .ok none ∧
    status (fundedBy (first ++ [⟨.customer,6,60000⟩])) (atT 6 14) = began 2 12 6 14 ∧
    status (fundedBy (first ++ [⟨.customer,10,60000⟩])) (atT 10 14) = began 2 12 8 16 ∧
    status (condition [payment] .timelyActionEstablished) (atT 9 18) = began 2 12 6 14 := by
  repeat' first | apply And.intro | rfl

example :
    let due := Due.contractual (t 8 16)
    let timely := condition [payment] due
    let missed := condition [{payment with atTime := t 11 10}] due
    let reasonable := condition [] (.reasonableThrough 8)
    status timely (atT 6 13) = .ok none ∧ status timely (atT 6 14) = began 2 12 6 14 ∧
    status missed (atT 8 15) = .ok none ∧ status missed (atT 11 18) = began 2 12 8 16 ∧
    status (condition [{payment with recipient := "третье лицо"}] due) (atT 7 18) = .ok none ∧
    status reasonable (.endOfDay 8) = .ok none ∧ status reasonable (atT 9 0) = began 2 12 9 0 ∧
    status (condition [] .unsettled) (.endOfDay 20) = .error (.source (.commencement .deadlineUnsettled)) ∧
    ask timely (q "последний день" 13 18) = .ok (bank "покупатель" 100000) ∧
    ask timely (q "позже" 14 0) = .ok none ∧
    ask missed (q "последний день" 15 18) = .ok (bank "покупатель" 100000) ∧
    ask missed (q "позже" 16 0) = .ok none := by repeat' first | apply And.intro | rfl

-- После уступки получение первоначального документа остаётся фактом
-- из отношений с исходным бенефициаром. Обе даты и обе выплаты остаются в деле.
private def assigned : File String String :=
  let f := file .receipt allEvents
  let underlying : Cession.Move String String := ⟨"возврат аванса","поставщик","покупатель","фонд",t 6 12⟩
  let d : Cession.Deal String String := {id := "уступка",instrument := "Г",fromParty := "покупатель",toParty := "фонд"}
  let cash := fun k day who n => (⟨"Г",k,"банк",who,rub,day,n⟩ : Receipt String String)
  {f with
    original := {f.original with assignment := .withoutConsent}
    mainHistory := {moves := [underlying],completeThrough := some (t 30 20)}
    events := [⟨t 6 12,.assignment d⟩]
    caseData := {f.caseData with
      receipts := [cash "раннее" 4 "покупатель" 10000,cash "первое" 4 "покупатель" 25000,cash "новое" 9 "фонд" 30000]
      paymentOrder := fun r => some (if r.demand = "раннее" then 8 else 16)}}
example :
    let early := q "раннее" 4 7
    let old := q "первое" 4 10
    let newDemand := q "новое" 8 10 "фонд"
    let account : Recourse String String := {demands := [early,old,newDemand]}
    ask assigned early = .ok none ∧
    assigned.claim old (t 5 18) = .ok (bank "покупатель" 75000) ∧
    assigned.claim newDemand (t 8 18) = .ok (bank "фонд" 75000) ∧
    ask assigned newDemand = .ok (bank "фонд" 45000) ∧
    (assigned.recovery account (t 12 18)).map (fun r => r.regular) = .ok 55000 := by
  repeat' first | apply And.intro | rfl

-- Расчёт зачёта из § 14 получает дату выпуска из электронной истории.
-- Для требования, предъявленного в день получения гарантии, используется
-- установленная отметка предъявления внутри дня.
private def offsetBalance (hour : Nat) : Option (Except Error (Option (Obligation String (Transfer String)))) := do
  let f := file .receipt allEvents
  let p := q "зачёт" 4 hour
  let c := {f.caseData with demandOrder := fun _ => some hour}
  let s ← (f.stateAt (t 5 23)).toOption
  let active : Independence.Active String String := ⟨"К","банк","покупатель","RUB",2,3,20000,none,[]⟩
  let statement : Independence.Declaration String String := ⟨"З","Г","зачёт","К","банк","покупатель",20000,5,.received 5⟩
  let z : Independence.Offset String String := ⟨active,statement,5,none,false⟩
  let posted ← (z.caseAt s.initial c p.demand 5).toOption
  return ({f with caseData := posted}).claim p (t 7 18)

example : offsetBalance 8 = some (.ok none) ∧ offsetBalance 10 = some (.ok (bank "покупатель" 80000)) := ⟨rfl,rfl⟩

end Obligations.GuaranteeCommencementExamples
