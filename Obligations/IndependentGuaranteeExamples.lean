import Obligations.IndependentGuarantee

namespace Obligations.IndependentGuaranteeExamples
open IndependentGuarantee

private abbrev Doc := Document String String
private abbrev G := Terms String String
private def rub : Subject String := .money "RUB"
private def paper : Doc := {
  id := "G1", issuerKind := .bank, writing := ⟨.electronic,true,some "банк"⟩
  issueDate := some 1, principal := some "поставщик", beneficiary := some "покупатель"
  guarantor := some "банк", secured := some "поставка", subject := rub
  quantity := some (.fixed 100000), validity := some ⟨.dispatch,.dated 30⟩, callEvent := some "недопоставка"}
private def checked (doc : Doc) (identified : Option String := none) : Except Issue G := do
  let .independent terms ← doc.review identified | throw .requiresIndependentRules
  return terms
private def reviewed (doc : Doc) (beneficiary : Option String := none) :=
  (checked doc beneficiary).map fun g => (g.kind,g.beneficiary)
private def caseFile : Case String String := {sentOn := some 2}
private def demand : Demand String String :=
  ⟨"Q1","G1","покупатель","банк",rub,"недопоставка",100000,10⟩
private def duty (subject : Subject String) (qty : Nat) :=
  Money.paymentDuty "банк" "покупатель" (Transfer.mk subject) qty
private def ask (d : Doc) (c := caseFile) (q := demand) (day := 10) :=
  (checked d).bind fun g => g.claim c q day

example :
    reviewed paper = .ok (.bankGuarantee,"покупатель") ∧
    reviewed {paper with issuerKind := .otherCreditInstitution} = .ok (.bankGuarantee,"покупатель") ∧
    reviewed {paper with issuerKind := .commercialOrganization} = .ok (.commercialGuarantee,"покупатель") ∧
    reviewed {paper with beneficiary := none} (some "покупатель") = .ok (.bankGuarantee,"покупатель") ∧
    reviewed {paper with beneficiary := none} = .error .beneficiary ∧
    reviewed paper (some "посторонний") = .error .conflictingBeneficiary ∧
    reviewed {paper with writing := ⟨.oral,true,some "банк"⟩} = .error .writing ∧
    reviewed {paper with writing := ⟨.electronic,false,some "банк"⟩} = .error .writing ∧
    reviewed {paper with writing := ⟨.paper,true,some "чужой банк"⟩} = .error .issuerUnverified ∧
    reviewed {paper with issueDate := none} = .error .issueDate ∧
    reviewed {paper with secured := none} = .error .securedDuty ∧
    reviewed {paper with callEvent := none} = .error .callEvent ∧
    reviewed {paper with validity := none} = .error .duration ∧
    reviewed {paper with quantity := none} = .error .quantityClause := by
  repeat' first | apply And.intro | rfl

private def sale : Sale String (String × Nat) := ⟨"поставщик","покупатель",("прибор",10),100000⟩

example :
    let unnamed := {paper with beneficiary := none}
    let request : Request String String := ⟨"поставщик","банк","покупатель","поставка",1⟩
    let sent : Dispatch String String := ⟨"G1","банк","покупатель",2⟩
    let identify := fun delivery => (unnamed.reviewWithDispatch request delivery).map fun r =>
      match r with | .independent g => some g.beneficiary | .suretyRules _ => none
    identify sent = .ok (some "покупатель") ∧
    identify {sent with toParty := "посредник"} = .error .conflictingBeneficiary ∧
    identify {sent with document := "G2"} = .error .differentInstrument := ⟨rfl,rfl,rfl⟩
private def supply : Supply String String (SaleAct (String × Nat)) := {
  contract := "поставка", currency := "RUB"
  sale := ReciprocalPerformance.Exchange.ofSale sale 10000 (by decide) (by decide) (by decide)
  journal := [⟨.customer,3,100000⟩,⟨.provider,6,4⟩,⟨.provider,12,2⟩]
  refunds := [⟨14,5000⟩], completeThrough := 40}
private def measure : String → Option SupplyMeasure
  | "приёмка" => some .accepted
  | "неотработанный аванс" => some .unearnedAdvance
  | _ => none
private def reducing := {paper with quantity := some (.subtract (.fixed 100000) (.observed "приёмка"))}
private def payment (key : String) (day amount : Nat) : Receipt String String :=
  ⟨"G1",key,"банк","покупатель",rub,day,amount⟩
private def forSupply (doc : Doc) (day : Nat) (c := caseFile) (s := supply) (q := demand) :=
  (checked doc).bind fun g => s.claim g c q day measure

-- Одна продажа, тот же журнал главы 2. Две дополнительные единицы
-- приняты между предъявлением требования и исполнением гарантом.
example :
    forSupply paper 10 = .ok (duty rub 100000) ∧
    forSupply reducing 10 = .ok (duty rub 60000) ∧
    forSupply paper 13 = .ok (duty rub 100000) ∧
    forSupply reducing 13 = .ok (duty rub 40000) ∧
    forSupply {paper with quantity := some (.observed "неотработанный аванс")} 15 = .ok (duty rub 35000) ∧
    forSupply reducing 13 caseFile {supply with completeThrough := 11} = .error .undeterminedQuantity ∧
    forSupply paper 13 caseFile {supply with completeThrough := 11} = .ok (duty rub 100000) ∧
    forSupply reducing 13 caseFile {supply with contract := "другая поставка"} = .error .differentInstrument := by
  repeat' first | apply And.intro | rfl

-- Подстановка выраженной в тексте даты или внешнего показателя.
example :
    let indexed := {paper with quantity := some (.atMost 150000
        (.add (.fixed 100000) (.observed "удорожание")))}
    let dated := {paper with quantity := some (.fromDay 12 (.fixed 100000) (.fixed 130000))}
    let request := {demand with requested := 180000}
    ask indexed caseFile request 13 = .error .undeterminedQuantity ∧
    ask indexed {caseFile with observed := fun _ _ => some 80000} request 13 = .ok (duty rub 150000) ∧
    ask dated caseFile request 11 = .ok (duty rub 100000) ∧
    ask dated caseFile request 12 = .ok (duty rub 130000) ∧
    ask dated {caseFile with receipts := [payment "Q0" 8 100000]} request 12 = .ok none := by
  repeat' first | apply And.intro | rfl

example :
    let receipts := [payment "Q1" 11 10000,payment "Q0" 5 5000,payment "Q1" 19 8000,
      {payment "Q1" 11 6000 with guarantee := "G2"},{payment "Q1" 11 7000 with subject := .money "EUR"}]
    let c := {caseFile with receipts}
    forSupply reducing 13 c = .ok (duty rub 25000) ∧
    forSupply reducing 13 c supply {demand with requested := 20000} = .ok (duty rub 10000) ∧
    ask paper c {demand with id := "Q2", presentedOn := 30} 38 = .ok (duty rub 77000) ∧
    ask paper c {demand with presentedOn := 31} 38 = .ok none ∧
    ask paper caseFile {demand with fromParty := "поставщик"} 10 = .ok none ∧
    ask paper caseFile {demand with statedEvent := "иной случай"} 10 = .ok none ∧
    ask paper c {demand with presentedOn := 30} 38 = .error .chronology ∧
    ask paper {caseFile with sentOn := none} demand 10 = .ok none := by
  repeat' first | apply And.intro | rfl

-- Перечисление полного аванса берётся из того же журнала. Срок действия
-- заканчивается через 7 дней после него с оговорённым календарём.
example :
    let contingent := {paper with validity := some ⟨.event "аванс",.daysFromStart 7 (by decide)⟩}
    let full := ReciprocalPerformance.fullDay supply.sale supply.journal .customer 30
    let c := {caseFile with event := fun key => ⟨if key = "аванс" then full else none,none⟩,
                            calendar := ⟨[10]⟩}
    ask contingent c {demand with presentedOn := 2} 10 = .ok none ∧
    ask contingent c {demand with presentedOn := 3} 10 = .ok (duty rub 100000) ∧
    ask contingent c {demand with presentedOn := 11} 13 = .ok (duty rub 100000) ∧
    ask contingent c {demand with presentedOn := 12} 13 = .ok none ∧
    ask contingent {c with sentOn := some 9} {demand with presentedOn := 12} 13 = .ok none := by
  repeat' first | apply And.intro | rfl

private def inKind (asset : Subject String) :=
  let g := {paper with subject := asset, quantity := some (.fixed 30)}
  let q := {demand with subject := asset, requested := 20}
  ask g {caseFile with ordinaryNoncashRules := true} q 10

example :
    inKind (.shares "выпуск А") = .ok (duty (.shares "выпуск А") 20) ∧
    inKind (.bonds "выпуск Б") = .ok (duty (.bonds "выпуск Б") 20) ∧
    inKind (.genericGoods "тонны стали") = .ok (duty (.genericGoods "тонны стали") 20) :=
  ⟨rfl,rfl,rfl⟩

example :
    let metal := Subject.genericGoods "сталь марки А, тонны"
    let g := {paper with subject := metal, quantity := some (.fixed 30)}
    ask g caseFile {demand with subject := metal, requested := 20} 10 = .error .performanceNeedsAdaptation ∧
    ask g {caseFile with ordinaryNoncashRules := true} demand 10 = .ok none := ⟨rfl,rfl⟩

-- Тот же состав участников, но заем вместо поставки. После признания
-- сделки недействительной установлен иной срок возврата полученного.
example :
    let loan : Security.Installments String String := ⟨"заём","поставщик","покупатель",1,
      100000,[⟨8,100000⟩],by decide,[⟨9,20000⟩]⟩
    let g := {paper with secured := some "заём", callEvent := some "просрочка"}
    let q := {demand with statedEvent := "просрочка"}
    let runCase := fun status => (checked g).bind fun terms => withLoan terms loan status "RUB" caseFile q 10
    let refund : Security.LoanStatus := .invalid (.fixed ⟨20,20,by decide⟩)
    let principal := Money.paymentDuty "поставщик" "покупатель" (Transfer.mk rub) 80000
    runCase .binding = .ok (.contract,principal,duty rub 100000) ∧
    runCase refund = .ok (.restitution,none,duty rub 100000) := ⟨rfl,rfl⟩

-- Выданный физическим лицом документ соотносится с ранее проверенными
-- условиями поручительства. С основного должника причитается лишь 40 000.
example :
    let person := {paper with
      issuerKind := .other, guarantor := some "Иван"
      writing := ⟨.paper,true,some "Иван"⟩}
    let t : Surety.Terms String String := {
      id := "G1", debtor := "поставщик", creditor := "покупатель", surety := "Иван"
      formation := .writtenOfferAccepted, scope := .specified "поставка", effectiveFrom := 2
      totalPaymentLimit := some 100000}
    let debt : Surety.Debt String String := ⟨"поставка","поставщик","покупатель",40000,{},{}⟩
    (person.review.bind fun r => suretyAmount r t debt 13 [] "RUB") = .ok 40000 ∧
    (person.review.bind fun r => suretyAmount r {t with totalPaymentLimit := none}
      {debt with overduePrincipal := 180000} 13 [⟨"поставка",12,.principal,15000,some "G1"⟩] "RUB") =
      .ok 85000 ∧
    (person.review.bind fun r => suretyAmount r {t with formation := .oralAgreement} debt 13 [] "RUB") =
      .error (.suretyTerms .invalidWriting) ∧
    (paper.review.bind fun r => suretyAmount r t debt 13 [] "RUB") = .error .requiresIndependentRules := by
  repeat' first | apply And.intro | rfl

end Obligations.IndependentGuaranteeExamples
