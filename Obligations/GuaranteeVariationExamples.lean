import Obligations.GuaranteeVariation

namespace Obligations.GuaranteeVariationExamples
open IndependentGuarantee Variation

private abbrev F := File String String
private abbrev P := Presented String String
private def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
private def rub : Subject String := .money "RUB"
private def doc : Document String String := {
  id := "Г", issuerKind := .bank, writing := ⟨.paper,true,some "банк"⟩
  issueDate := some 1, principal := some "подрядчик", beneficiary := some "заказчик", guarantor := some "банк"
  secured := some "подряд", subject := rub, quantity := some (.fixed 100000)
  validity := some ⟨.dispatch,.dated 20⟩, callEvent := some "невозврат аванса"}
private def base : F := {original := doc, givenToPrincipal := t 2, caseData := {sentOn := some 2}}
private def withPower (p : ReservedPower String) : F :=
  {base with original := {doc with reservedPowers := [p]}}
private def entered (f : F) (list : List (Delivered String String)) := {f with events := list}
private def message (fromP toP : String) (d : Nat) (ord := 0) : Message String String :=
  ⟨"Г",fromP,toP,t d ord,.paper,none,true,true⟩
private def proposal (id : String) (ch : Change String) (made arrived : Nat)
    (route := Route.reserved) (reach : Reach String := .laterDemands) : Delivered String String :=
  ⟨t arrived 1,.notice ⟨id,ch,message "банк" "заказчик" made,route,reach⟩⟩
private def assent (id : String) (who : Source) (made arrived : Nat) (retro := false) :
    Delivered String String :=
  let fromP := if who = .beneficiary then "заказчик" else "подрядчик"
  ⟨t arrived 4,.assent ⟨id,who,message fromP "банк" made 2,true,retro⟩⟩
private def demand (id : String) (d : Nat) (ord := 2) (event := "невозврат аванса") : P :=
  ⟨⟨id,"Г","заказчик","банк",rub,event,180000,d⟩,ord⟩
private def duty (debtor creditor : String) (n : Nat) := Money.paymentDuty debtor creditor (Transfer.mk rub) n
private def bank := duty "банк" "заказчик"
private def principal := duty "подрядчик" "банк"
private def checkDecision (f : F) (time : Moment) :=
  (f.stateAt time).map fun s => s.decisions.head?.map Prod.snd
private def up := proposal "А" (.amount (.fixed 150000)) 5 6
private def down := proposal "Б" (.amount (.fixed 70000)) 5 6
private def stop := proposal "О" .revoke 5 6
private def approval := assent "А" .beneficiary 7 8
private def power : ReservedPower String := {scope := .changeAmount, withAssent := true}
private def normal := entered (withPower power) [up,approval]
private def q := demand "Т" 9

example :
    checkDecision (entered base [up]) (t 7) = .ok (some .noPower) ∧
    (entered base [stop]).claim q (t 11) = .ok (bank 100000) ∧
    checkDecision (entered (withPower {scope := .reduceFixed}) [up]) (t 7) = .ok (some .noPower) ∧
    (entered (withPower {scope := .reduceFixed}) [down]).claim q (t 11) = .ok (bank 70000) ∧
    (entered (withPower {scope := .fixedUpTo 149999}) [up]).claim q (t 11) = .ok (bank 100000) ∧
    checkDecision normal (t 8 3) = .ok (some .awaitingBeneficiary) ∧
    checkDecision normal (t 8 4) = .ok (some .accepted) ∧
    normal.claim (demand "до" 8 3) (t 10) = .ok (bank 100000) ∧
    normal.claim (demand "после" 8 5) (t 10) = .ok (bank 150000) := by
  repeat' first | apply And.intro | rfl

private def transport (n : Delivered String String) (medium : Medium) (channel : Option String)
    (auth := true) (textReliable := true) : Delivered String String :=
  match n.event with
  | .notice proposal => {n with event := .notice {proposal with message :=
      {proposal.message with medium,channel,authentic := auth,reliableText := textReliable}}}
  | _ => n

example :
    let plain := withPower {scope := .changeAmount}
    let special := withPower {scope := .changeAmount, form := some (.specified .electronic "SWIFT")}
    let digital := transport up .electronic (some "SWIFT")
    (entered plain [transport up .oral none]).claim q (t 11) = .ok (bank 100000) ∧
    (entered plain [digital]).claim q (t 11) = .ok (bank 150000) ∧
    (entered special [transport up .electronic (some "почта")]).claim q (t 11) = .ok (bank 100000) ∧
    (entered special [digital]).claim q (t 11) = .ok (bank 150000) ∧
    (entered special [transport up .electronic (some "SWIFT") false]).claim q (t 11) = .ok (bank 100000) ∧
    (entered plain [transport up .paper none true false]).claim q (t 11) = .ok (bank 100000) ∧
    (entered (withPower {scope := .changeAmount, form := some .oral}) [transport up .oral none]).claim q (t 11) =
      .ok (bank 150000) := by repeat' first | apply And.intro | rfl

example :
    let reserved := withPower {scope := .revoke,condition := some "суд признал сделку недействительной"}
    let judgment := fun (key : String) (time : Moment) =>
      some (key == "суд признал сделку недействительной" && 5 ≤ time.day)
    let file := {entered reserved [stop] with condition := judgment}
    file.claim q (t 11) = .ok none ∧
    file.claim (demand "прежнее" 4) (t 11) = .ok (bank 100000) ∧
    ({file with condition := fun _ _ => some false}).claim q (t 11) = .ok (bank 100000) ∧
    (entered reserved [stop]).claim q (t 11) = .error .evidenceMissing ∧
    (entered base [proposal "О" .revoke 5 6 .joint,assent "О" .beneficiary 7 8]).claim q (t 11) =
      .ok none ∧
    (entered base [proposal "А" (.amount (.fixed 150000)) 5 6 .joint,approval]).claim q (t 11) =
      .ok (bank 150000) := by repeat' first | apply And.intro | rfl

example :
    let unknown := proposal "Б" (.amount (.fixed 70000)) 5 6 .reserved .needsInterpretation
    let earlier := proposal "Б" (.amount (.fixed 70000)) 5 6 .reserved (.including ["ранее"])
    let simple := withPower {scope := .reduceFixed}
    let extended := withPower {scope := .reduceFixed,includesEarlierDemands := true}
    (entered simple [unknown]).claim (demand "ранее" 4) (t 11) = .error .priorDemandScope ∧
    (entered simple [earlier]).claim (demand "ранее" 4) (t 11) = .ok (bank 100000) ∧
    (entered extended [earlier]).claim (demand "ранее" 4) (t 11) = .ok (bank 70000) ∧
    (entered extended [earlier]).claim (demand "другое" 4) (t 11) = .ok (bank 100000) ∧
    (entered (withPower power) [up,assent "Б" .beneficiary 7 8]).claim q (t 11) = .ok (bank 100000) ∧
    (entered (withPower power) [up,assent "А" .principal 7 8]).claim q (t 11) = .ok (bank 100000) := by
  repeat' first | apply And.intro | rfl

private def payment (id : String) (d n : Nat) : Receipt String String :=
  ⟨"Г",id,"банк","заказчик",rub,d,n⟩
private def withCash (f : F) (cash : List (Receipt String String)) : F :=
  {f with caseData := {f.caseData with receipts := cash}, withinDay := fun _ => some 6}
private def paidCase := withCash normal [payment "Т" 11 140000]
private def mandate : Recourse String String := {demands := [q]}
private def account (f : F) (m := mandate) (day := 16) :=
  (f.recovery m (t day 9)).map fun r => (r.regular,r.bySeparatePermission,r.onPrincipal)

example :
    let later := assent "А" .principal 12 13
    let earlier := assent "А" .principal 9 10
    let returned := {mandate with repaid := [(t 15,25000)]}
    paidCase.claim q (t 12) = .ok (bank 10000) ∧
    account normal = .ok (0,0,none) ∧
    account paidCase = .ok (100000,0,principal 100000) ∧
    account {paidCase with events := [up,approval,earlier]} = .ok (140000,0,principal 140000) ∧
    account {paidCase with events := [up,approval,later]} = .ok (100000,0,principal 100000) ∧
    account {paidCase with events := [up,approval,assent "А" .principal 12 13 true]} returned =
      .ok (140000,0,principal 115000) ∧
    account paidCase {mandate with permissions := [⟨"Г","Т","банк","подрядчик",t 11 6,t 13,130000⟩]} =
      .ok (100000,30000,principal 130000) := by repeat' first | apply And.intro | rfl

example :
    let old := payment "Р" 4 100000
    let closed := withCash normal [old]
    let small := withCash normal [{old with quantity := 40000}]
    let earlier := demand "Р" 3
    closed.claim q (t 12) = .ok none ∧
    checkDecision closed (t 8 5) = .ok (some .noMatchingProposal) ∧
    small.claim q (t 12) = .ok (bank 110000) ∧
    (withCash normal [payment "Р" 7 100000]).claim q (t 12) = .ok none ∧
    account (withCash normal [payment "Р" 4 40000,payment "Т" 11 100000])
      {mandate with demands := [earlier,q]} = .ok (100000,0,principal 100000) ∧
    (entered (withPower {scope := .changeExpiry}) [proposal "С" (.expiry (.dated 25)) 18 19]).claim
      (demand "позднее" 23) (t 24) = .ok (bank 100000) ∧
    (entered (withPower {scope := .changeExpiry}) [proposal "С" (.expiry (.dated 25)) 21 22]).claim
      (demand "позднее" 23) (t 24) = .ok none := by repeat' first | apply And.intro | rfl

-- Остаток, израсходованный по расширенному гарантийному случаю, живёт
-- в общем внешнем пределе. Для старых условий принципала эта выплата
-- не расходует внутреннюю сумму согласованного покрытия.
example :
    let opened := {doc with reservedPowers := [{scope := .changeCallEvent},{scope := .changeAmount}]}
    let different := proposal "И" (.callEvent "дефект") 5 6
    let back := proposal "В" (.callEvent "невозврат аванса") 11 12
    let raised := proposal "А" (.amount (.fixed 150000)) 7 8
    let events := [different,raised,back]
    let f := withCash {base with original := opened,events}
      [payment "Д" 10 30000,payment "Т" 14 100000]
    let m : Recourse String String := {demands := [demand "Д" 9 2 "дефект",demand "Т" 13]}
    account f m = .ok (100000,0,principal 100000) ∧
    f.claim (demand "ещё" 15) (t 16) = .ok (bank 20000) := ⟨rfl,rfl⟩

-- В тексте с самого начала записан лимит за вычетом принятых работ.
-- Для его расчёта не требуется нового волеизъявления.
example :
    let formula := Quantity.subtract (.fixed 100000) (.observed "стоимость принятых работ")
    let f : F := {base with original := {doc with quantity := some formula}, caseData :=
      {base.caseData with observed := fun key day =>
        if key = "стоимость принятых работ" then some (if day < 9 then 0 else 40000) else none}}
    f.claim (demand "раннее" 7) (t 8) = .ok (bank 100000) ∧
    f.claim q (t 11) = .ok (bank 60000) := ⟨rfl,rfl⟩

-- В день получения согласия бенефициара порядок событий решает,
-- исчерпал ли прежний платёж гарантию до увеличения суммы.
example :
    let cash := withCash normal [payment "Р" 8 100000]
    let sameDay := withCash normal [payment "Т" 9 1000]
    ({cash with withinDay := fun _ => some 3}).claim q (t 12) = .ok none ∧
    cash.claim q (t 12) = .ok (bank 50000) ∧
    ({cash with withinDay := fun _ => none}).claim q (t 12) = .error .orderOfPayment ∧
    ({cash with withinDay := fun _ => some 4}).claim q (t 12) = .error .collision ∧
    ({sameDay with withinDay := fun _ => none}).claim q (t 12) = .error .orderOfPayment ∧
    account {sameDay with withinDay := fun _ => some 2} = .error .collision := by
  repeat' first | apply And.intro | rfl

-- § 14 проводит зачёт по исходной гарантии. § 15 получает созданную им
-- запись и сохраняет её в общем пределе после повышения суммы гарантии.
private def postedBeforeChange : Option F := do
  let first := demand "Р" 3
  let initial ← (normal.stateAt (t 4)).toOption
  let counter : Independence.Active String String :=
    ⟨"К","банк","заказчик","RUB",2,3,20000,none,[]⟩
  let notice : Independence.Declaration String String :=
    ⟨"З","Г","Р","К","банк","заказчик",20000,4,.received 4⟩
  let offset : Independence.Offset String String := ⟨counter,notice,3,none,false⟩
  let ledger ← (offset.caseAt initial.initial normal.caseData first.demand 4).toOption
  return {normal with caseData := ledger, withinDay := fun _ => some 6}

example :
    let m : Recourse String String := {demands := [demand "Р" 3,q]}
    (postedBeforeChange.map fun f => f.claim q (t 12)) = some (.ok (bank 130000)) ∧
    (postedBeforeChange.map fun f => account f m) = some (.error .offsetTreatment) ∧
    (postedBeforeChange.map fun f => account f {m with offsetCompensable := fun _ => some true}) =
      some (.ok (20000,0,principal 20000)) ∧
    (postedBeforeChange.map fun f => account f {m with offsetCompensable := fun _ => some false}) =
      some (.ok (0,0,none)) := by repeat' first | apply And.intro | rfl

end Obligations.GuaranteeVariationExamples
