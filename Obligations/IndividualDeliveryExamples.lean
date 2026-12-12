import Obligations.IndividualDelivery
import Obligations.SaleLifecycle

namespace Obligations.IndividualDeliveryExamples
open Damages Damages.IndividualDelivery
open Surety (Moment)
private def d (day : Nat) (hour := 12) : Moment := ⟨day,hour⟩
private def yes (day : Nat) := ClaimTransfer.Statutory.Evidence.decided true (d day)
private def item := "станок № 78"
private def seller := "продавец"
private def buyerA := "первый покупатель"
private def buyerB := "второй покупатель"
private def give : Right → String → Option (SaleAct String)
  | .real .ownership, what => some (.transferOwnership what)
  | _,_ => none
private abbrev C := Claim String String (SaleAct String)
private abbrev R := Roster String String (SaleAct String)
private def saleClaim (buyer : String) (formed : Nat) : C :=
  let sale : Sale String String := ⟨seller,buyer,item,4000⟩
  let r : Ref String String := ⟨"продажа "++buyer,"передача","непередача",seller,buyer,d 11 0⟩
  let m : PerformanceAfterLiability.Matter String String (SaleAct String) := {
    contract := r.contract,principalDuty := r.duty,performance :=
      sale.deliveryCase 10 20 .pending ⟨True,False,False⟩ (fun _ => False) False,
    breach := ⟨r,.liable⟩,failure := .total,understood := yes 11,coversPerformance := yes 15,
    file := {ref := r,market := {place := "Москва",currency := "рубль"},completeThrough := d 31,
             heads := [⟨"утрата исполнения",d 12,yes 12,.actual (.established 4000 (d 12))⟩,
                       ⟨"потери от задержки",d 13,yes 13,.actual (.established 900 (d 13))⟩]},
    sanction := {ref := r,currency := "рубль",incident :=
      ⟨r.duty,seller,buyer,.contract,fun _ => some 4000,fun _ => .liable⟩,throughDay := 20}}
  {thing := item,right := .real .ownership,matter := m,arose := .exact (d formed) (d formed),
   applicable := yes 2,substituteHeads := ["утрата исполнения"],substitutePayments := ["стоимость"]}
private def a := saleClaim buyerA 2
private def b := saleClaim buyerB 5
private def suit (c : C) (day : Nat) (kind := FilingKind.delivery) : Filing String String :=
  ⟨c.matter.file.ref,c.matter.file.ref.creditor,seller,kind,d day,yes day⟩
private def roster : R := {thing := item,debtor := seller,completeThrough := d 30,initial := .debtor,
                           claims := [a,b],filings := [suit b 12,suit a 16]}
private def assess (r := roster) (c := a) (day := 20) := r.assess c.matter.file.ref give (d day) (d 30)
private def unclear (c : C) := {c with arose := .interval (d 1) (d 6) (d 10)}
private def unresolved := {roster with claims := [unclear a,unclear b]}
private def moneyChoice (c : C) := {c with damagesInstead := some ⟨c.matter.file.ref.creditor,d 18,yes 18⟩}

example :
    assess = .ok (.preferred none) ∧ assess roster b = .ok .anotherCreditor ∧
    assess {roster with claims := [b,a],filings := roster.filings.reverse} = .ok (.preferred none) ∧
    assess unresolved = .ok .anotherCreditor ∧ assess unresolved b = .ok (.preferred none) ∧
    assess {unresolved with filings := []} = .ok .priorityOpen ∧
    assess {unresolved with filings := [suit a 12,suit b 12]} = .ok .priorityOpen ∧
    assess {unresolved with filings := [suit b 12 .damages,suit b 13 .demandLetter,suit a 17]} = .ok (.preferred none) ∧
    assess {unresolved with filings := [suit a 12,{suit b 16 with counts := .pending}]} = .ok (.preferred none) ∧
    assess {unresolved with filings := [suit a 16,{suit b 12 with counts := .pending}]} = .error (.proof item) ∧
    assess {unresolved with claims := [{a with arose := .awaitingEvidence},b]} = .error (.proof item) ∧
    assess {unresolved with claims := [a,{b with arose := .interval (d 3) (d 7) (d 10)}]} = .ok (.preferred none) ∧
    assess {roster with claims := [moneyChoice a,b]} b 17 = .ok .anotherCreditor ∧
    assess {roster with claims := [moneyChoice a,b]} b 18 = .ok (.preferred none) ∧
    assess {roster with claims := [moneyChoice a,b]} = .ok .damagesChosen := by
  repeat' first | apply And.intro | rfl

/-- Волеизъявление датировано днём 18, подтверждение доступно в день 25.
Дата оценки остаётся одной и той же для обоих покупателей. -/
example :
    let chosen := {a with damagesInstead := some ⟨buyerA,d 18,yes 25⟩}
    let r := {roster with claims := [chosen,b]}
    let amount := fun (c : C) seen =>
      (r.money c.matter.file.ref (d 20) (d seen) Prod.mk).map (fun award => award.damages)
    r.assess a.matter.file.ref give (d 20) (d 24) = .error (.proof "передача") ∧
    amount a 24 = .error (.proof "передача") ∧
    r.assess a.matter.file.ref give (d 20) (d 25) = .ok .damagesChosen ∧
    amount a 25 = .ok 4900 ∧
    r.assess b.matter.file.ref give (d 20) (d 25) = .ok (.preferred none) ∧
    amount b 24 = .ok 900 ∧ amount b 25 = .ok 900 := by
  intro chosen r amount
  have selected := r.elected_value chosen give (.transferOwnership item) (d 20) (d 25) (d 18) (d 25) Prod.mk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl
  have independent := r.money_without_value b (d 20) (d 25) Prod.mk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨rfl,rfl,selected.1,?_,rfl,rfl,?_⟩
  · change (r.money chosen.matter.file.ref (d 20) (d 25) Prod.mk).map (fun award => award.damages) = _
    rw [selected.2.2]
    rfl
  · change (r.money b.matter.file.ref (d 20) (d 25) Prod.mk).map (fun award => award.damages) = _
    rw [independent]
    rfl

-- Два одновременных подтверждённых иска оставляют очерёдность открытой.
-- Третьему кредитору для включения в эту группу нужно подтвердить свой иск.
private def third := unclear (saleClaim "третий покупатель" 6)
private def simultaneous := {unresolved with
  claims := [unclear a,third,unclear b]
  filings := [suit a 12,{suit third 12 with counts := .pending},suit b 12]}
example :
    assess simultaneous a = .ok .priorityOpen ∧
    assess simultaneous b = .ok .priorityOpen ∧
    assess simultaneous third = .error (.proof item) ∧
    assess {simultaneous with claims := simultaneous.claims.reverse} third =
      .error (.proof item) := ⟨rfl,rfl,rfl,rfl⟩

-- Одна и та же ошибка в дате подтверждения иска влияет на результат
-- только при переходе к сравнению исков.
private def misdatedSuit := {suit b 12 with counts := yes 11}
example :
    assess {simultaneous with filings := [misdatedSuit]} a = .error .chronology ∧
    assess {simultaneous with claims := simultaneous.claims.reverse, filings := [misdatedSuit]} a =
      .error .chronology ∧
    assess {roster with filings := [misdatedSuit]} a = .ok (.preferred none) := ⟨rfl,rfl,rfl⟩

-- Две самостоятельные ошибки у конкурентов. Порядок записей определяет,
-- о какой ошибке сообщено первой; приоритет кредитору в обоих случаях не присвоен.
private def malformedOrigin := {b with arose := .exact (d 5) (d 4)}
private def missingEvidence := {saleClaim "третий покупатель" 6 with applicable := .pending}
example :
    assess {roster with claims := [a,malformedOrigin,missingEvidence]} = .error .chronology ∧
    assess {roster with claims := [a,missingEvidence,malformedOrigin]} =
      .error (.proof missingEvidence.matter.file.ref.duty) := ⟨rfl,rfl⟩

-- Две записи одного конкурента делают реестр неоднозначным. Запись по
-- другой вещи пропускается даже при совпадении ссылки на обязательство.
example :
    assess {roster with claims := [b,a,b]} = .error .scope ∧
    assess {roster with claims := [b,b,a]} = .error .scope ∧
    assess {roster with claims := [a,b,a]} = .error .scope ∧
    assess {roster with claims := [b,{b with thing := "запасной станок"},a]} =
      .ok (.preferred none) := ⟨rfl,rfl,rfl,rfl⟩

example : roster.MayObtain a give (d 20) (d 30) := by
  refine ⟨List.Mem.head _,⟨none,rfl⟩,⟨rfl,rfl,rfl⟩,⟨by decide,True.intro⟩,?_⟩
  rintro ⟨_,impossible⟩
  exact impossible

private def change (day : Nat) (state : Holding String String) : Change String String :=
  ⟨item,seller,d day,d day,state⟩
private def sold := change 15 (.conveyed buyerB .ownership (some b.matter.file.ref))
private def held (kind : Temporary) := change 15 (.temporary "держатель" kind)
private def gone := {roster with changes := [sold]}
example :
    assess gone a 14 = .ok (.preferred none) ∧ assess gone = .ok .propertyPassed ∧
    assess gone b = .ok .alreadyDelivered ∧
    assess {roster with changes := [held .custody]} = .ok (.preferred (some "держатель")) ∧
    assess {roster with changes := [held .lease]} = .ok (.preferred (some "держатель")) ∧
    assess {roster with changes := [held .gratuitousUse]} = .ok (.preferred (some "держатель")) ∧
    assess {roster with changes := [change 15 .absent]} = .ok .unavailable ∧
    assess {roster with changes := [held .custody,sold]} = .error .conflictingPossession ∧
    assess {roster with changes := [{sold with thing := "станок № 79"}]} = .ok (.preferred none) ∧
    assess {gone with changes := [sold,change 19 .debtor]} b = .ok .alreadyDelivered ∧
    assess {gone with changes := [sold,change 19 .debtor]} = .error (.proof a.matter.file.ref.duty) := by
  repeat' first | apply And.intro | rfl

-- Ошибочная хронология передачи значима при выборе убытков, но не мешает
-- установить, что на более раннем срезе срок требования ещё не наступил.
private def prematureRecord := {sold with atTime := d 8, known := d 7}
example :
    assess {roster with changes := [prematureRecord]} a 9 = .ok .notOutstanding ∧
    assess {roster with claims := [moneyChoice a,b],changes := [prematureRecord]} a 20 =
      .error .chronology := ⟨rfl,rfl⟩

private def cash (r : R) (c : C) (day := 20) :=
  (r.money c.matter.file.ref (d day) (d 30) Prod.mk).map (fun award => award.damages)
/-- Вещь передана по договору второго покупателя. Возвращение вещи
продавцу не устраняет исполнение именно этого договора. -/
example :
    let c := moneyChoice a
    let r := {gone with claims := [c,b],changes := [sold,change 19 .debtor]}
    r.noDelivery c (d 20) (d 30) ∧ ¬ r.noDelivery b (d 20) (d 30) ∧
      assess r c = .ok .damagesChosen ∧ ¬ r.MayObtain c give (d 20) (d 30) ∧
      cash r c = .ok 4900 ∧ cash r b = .ok 900 := by
  intro c r
  have openClaim : r.noDelivery c (d 20) (d 30) := by
    intro only
    cases only
    · exact ⟨some .propertyPassed,rfl,by simp⟩
    · exact ⟨none,rfl,by simp⟩
  have result := r.elected_unfulfilled c give (.transferOwnership item) (d 20) (d 30)
    (d 18) (d 18) Prod.mk rfl rfl rfl rfl openClaim rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl rfl rfl
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨openClaim,?_,result.1,result.2.1,?_,rfl⟩
  · intro noDelivery
    obtain ⟨status,read,different⟩ := noDelivery true
    exact different (Except.ok.inj read.symm)
  · unfold cash
    rw [result.2.2]
    rfl

/-- Документ о передаче другому покупателю ещё не поступил. Он нужен
для решения о вещи, но не меняет выплату первому по его договору. -/
example :
    let c := moneyChoice a
    let r := {gone with claims := [c,b],changes := [{sold with known := d 25}]}
    r.unfulfilledForMoney c (d 20) (d 24) ∧
    ¬ r.noDelivery c (d 20) (d 24) ∧ r.noDelivery c (d 20) (d 25) ∧
    r.assess c.matter.file.ref give (d 20) (d 24) = .error (.proof item) ∧
      (r.money c.matter.file.ref (d 20) (d 24) Prod.mk).map (fun award => award.damages) = .ok 4900 ∧
      r.assess c.matter.file.ref give (d 20) (d 25) = .ok .damagesChosen ∧ cash r c = .ok 4900 :=
  by
    intro c r
    have valid : r.unfulfilledForMoney c (d 20) (d 24) := by
      refine ⟨?_,none,rfl,by simp⟩
      intro impossible
      have review : r.deliveryReview c (d 20) (d 24) = .error (.proof item) := rfl
      rw [review] at impossible
      cases impossible
    have result := r.elected_reviewed c give (.transferOwnership item) (d 20) (d 24)
      (d 18) (d 18) Prod.mk rfl rfl rfl rfl valid rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl rfl rfl
      (by decide) rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨valid,?_,?_,result.1,?_,rfl,rfl⟩
    · intro checked
      obtain ⟨status,read,_⟩ := checked false
      change (Except.error (.proof item) : Except (Damages.IndividualDelivery.Issue String) (Option (Damages.IndividualDelivery.Outcome String))) = .ok status at read
      cases read
    · intro only
      cases only
      · exact ⟨some .propertyPassed,rfl,by simp⟩
      · exact ⟨none,rfl,by simp⟩
    · rw [result.2.2]
      rfl

/-- Общая выписка для проверки двух договоров в одной ведомости. -/
def lateSalePair :=
  (give,{gone with claims := [moneyChoice a,moneyChoice b],changes := [{sold with known := d 25}]},
   moneyChoice a,moneyChoice b)

/-- Тот же документ касается исполнения второго договора. Пока он
недоступен, стоимость нельзя включить в расчёт по этому договору. -/
example :
    let c := moneyChoice b
    let r := {gone with claims := [a,c],changes := [{sold with known := d 25}]}
    ¬ r.unfulfilledForMoney c (d 20) (d 24) ∧
    r.assess c.matter.file.ref give (d 20) (d 24) = .error (.proof item) ∧
    r.money c.matter.file.ref (d 20) (d 24) Prod.mk = .error (.proof item) ∧
    r.assess c.matter.file.ref give (d 20) (d 25) = .ok .alreadyDelivered ∧
    (r.money c.matter.file.ref (d 20) (d 25) Prod.mk).map (fun award => award.damages) = .ok 900 := by
  intro c r
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  rintro ⟨_,status,read,_⟩
  change (Except.error (.proof item) : Except (Damages.IndividualDelivery.Issue String)
    (Option (Damages.IndividualDelivery.Outcome String))) = .ok status at read
  cases read

private def receipt (c : C) (what : Credit String) (id : String) (n : Nat) : Receipt String String :=
  ⟨c.matter.file.ref,id,"рубль",d 19,d 19,what,n⟩
private def paid (c : C) (rows : List (Receipt String String)) :=
  {c with matter := {c.matter with file := {c.matter.file with receipts := rows}}}
example :
    cash roster a = .ok 900 ∧
    cash {roster with claims := [moneyChoice a,b]} a 17 = .ok 900 ∧
    cash {roster with claims := [moneyChoice a,b]} a 18 = .ok 4900 ∧
    cash {gone with claims := [moneyChoice a,b]} a = .ok 4900 ∧
    cash {gone with claims := [a,moneyChoice b]} b = .ok 900 ∧
    cash {gone with changes := [sold,change 19 .debtor],claims := [a,moneyChoice b]} b = .ok 900 ∧
    cash {roster with claims := [paid (moneyChoice a) [receipt a .paidDamages "стоимость" 1000],b]} a = .ok 3900 ∧
    cash {roster with claims := [paid a [receipt a .paidDamages "стоимость" 1000],b]} a =
      .error (.damages .incompatibleCredit) ∧
    cash {roster with claims := [paid a [receipt a .paidDamages "задержка" 300],b]} a = .ok 600 := by
  repeat' first | apply And.intro | rfl

set_option maxRecDepth 8192 in
example :
    let c := paid (moneyChoice a) [receipt a .paidDamages "стоимость" 1000]
    let r := {roster with claims := [c,b]}
    r.assess c.matter.file.ref give (d 20) (d 30) = .ok .damagesChosen ∧
      ¬ r.MayObtain c give (d 20) (d 30) ∧ cash r c = .ok 3900 := by
  intro c r
  have check := r.elected_value c give (.transferOwnership item) (d 20) (d 30) (d 18) (d 18) Prod.mk
    rfl rfl rfl rfl rfl rfl rfl rfl rfl ⟨rfl,rfl⟩ rfl rfl rfl rfl (by decide)
    rfl rfl rfl rfl rfl rfl rfl rfl
  refine ⟨check.1,check.2.1,?_⟩
  unfold cash
  rw [check.2.2]
  rfl

private def compensationSnapshot (chosen : Bool) (amount : Nat) :=
  let c := paid (if chosen then moneyChoice a else a) [receipt a .paidDamages "стоимость" amount]
  let r := {roster with claims := [c,b]}
  (assess r c,c.matter.status (d 20) (d 30),cash r c)

set_option maxRecDepth 8192 in
example :
    compensationSnapshot true 1000 = (.ok .damagesChosen,.ok .retained,.ok 3900) ∧
    compensationSnapshot true 4900 = (.ok .damagesChosen,.ok (.released .compensation),.ok 0) ∧
    compensationSnapshot false 4900 = (.ok .released,.ok (.released .compensation),.ok 0) :=
  ⟨rfl,rfl,rfl⟩

private def forRight (right : Right) : Claim String String (Right × String) :=
  let m := a.matter
  let duty : Obligation String (Right × String) := ⟨seller,buyerA,.perform (right,item)⟩
  {thing := item,right,arose := a.arose,applicable := a.applicable,matter := {
    contract := m.contract,principalDuty := m.principalDuty,performance :=
      ⟨⟨duty,10,.pending⟩,20,m.performance.claimFacts,fun _ => False,False⟩,
    breach := m.breach,failure := m.failure,understood := m.understood,coversPerformance := m.coversPerformance,
    file := m.file,sanction := m.sanction}}
private def useCase (right : Right) (s : Holding String String) (compatible : ClaimTransfer.Statutory.Evidence) :=
  let c := {forRight right with compatibleWithOccupancy := compatible}
  let r : Roster String String (Right × String) :=
    {thing := item,debtor := seller,completeThrough := d 30,initial := s,claims := [c]}
  r.assess c.matter.file.ref (fun title obj => some (title,obj)) (d 20) (d 30)
example :
    useCase (.real .economicManagement) .debtor .pending = .ok (.preferred none) ∧
    useCase (.real .operationalManagement) .debtor .pending = .ok (.preferred none) ∧
    useCase .paidUse .debtor .pending = .ok (.preferred none) ∧
    useCase .paidUse (.temporary "арендатор" .lease) (.decided false (d 15)) = .ok .unavailable ∧
    useCase .paidUse (.temporary "арендатор" .lease) .pending = .error (.proof a.matter.file.ref.duty) ∧
    useCase .paidUse (.conveyed "третье лицо" .economicManagement none) .pending = .ok .propertyPassed := by
  repeat' first | apply And.intro | rfl

end Obligations.IndividualDeliveryExamples
