import Obligations.Forgiveness
import Obligations.Impossibility
import Obligations.PublicAct
import Obligations.Death

/-! Проверки по контрпримерам к коммиту d603759. Входят в обычную сборку
`lake build`. Даты — номера дней одного дела. -/
namespace Obligations.Audit

open Discharge
open ClaimTransfer.Statutory (Evidence)

private def day (n : Nat) : Surety.Moment := ⟨n, 0⟩
private def proved (n : Nat) : Evidence := .decided true (day n)
private def absent : Evidence := .decided false (day 1)
private abbrev Key := Target String String

private def initialBook (key : Key) (amount : Nat) (divisible : Bool) : Book String String :=
  let ref := Damages.Ref.mk key.contract key.duty "просрочка" key.debtor key.creditor (day 21)
  {duties := [⟨{schedule := ⟨ref, day 1, amount, [⟨day 21, amount⟩], [], day 30⟩}, divisible⟩]}

private def price : Key := ⟨"продажа", "цена", "покупатель", "продавец"⟩

private def waiver (id : String) (n : Nat) (amount := 40) : Forgiveness.Release String := {
  id, main := price, formation := .signed (day n) (proved n)
  creditorAssented := proved n, otherwiseValid := proved n, thirdPartyRightsIntact := proved n
  donativeIntent := absent, giftPermitted := absent
  coverage := .sum amount {principal := price}
}

private def twoReleases (first second : Forgiveness.Release String) := do
  let one ← first.apply (initialBook price 100 true) (day 20) (day 20)
  let two ← second.apply one.book (day 20) (day 20)
  return (one.status, two.status, ← two.book.remaining price (day 20) (day 20))

/-- Две самостоятельные подписанные сделки с разными датами сокращают долг
на 40 каждая. Меняем лишь порядок передачи документов в расчёт. -/
theorem releaseOrderPreservesBalance :
    let early := waiver "первая" 5
    let late := waiver "вторая" 9
    twoReleases early late = .ok (.confirmed, .confirmed, 20) ∧
    twoReleases late early = .ok (.confirmed, .confirmed, 20) := ⟨rfl, rfl⟩

private def painting : Key := ⟨"продажа", "передать картину", "продавец", "покупатель"⟩
private def sale := initialBook painting 1 false

private def embargo : PublicAct.Ban String := {
  id := "запрет вывоза", issuer := ⟨.state, "орган", "государство"⟩, target := painting
  issued := day 7, starts := day 10, binding := proved 10, prevents := proved 10
  legalAlternative := absent, causedByDebtorWrong := absent
  lift := some ⟨.repealed, day 15, proved 15⟩
  agreementExcludesRevival := absent, natureExcludesRevival := absent
}

private def fire : Impossibility.Loss String := {
  id := "пожар", target := painting, when := day 12, occurred := proved 12
  means := ⟨absent, absent, proved 12⟩, debtorRisk := .assessed absent
  otherCreditorRisk := absent, creditorCausedByFault := absent
}

private def embargoThenFire := do
  let blocked ← PublicAct.project sale [embargo] (day 20) (day 20)
  let loss ← fire.apply blocked.legal (day 20) (day 20)
  return (loss.status, ← loss.inKind)

private def fireThenEmbargo := do
  let loss ← fire.apply sale (day 20) (day 20)
  let blocked ← PublicAct.project loss.book [embargo] (day 20) (day 20)
  return (loss.status, ← blocked.performance.remaining painting (day 20) (day 20))

/-- Во время временного запрета погибла единственная картина. Обе истории
проверяются после отмены запрета. Даты запрета, гибели и отмены фиксированы. -/
theorem destroyedPaintingStaysUnavailable :
    embargoThenFire = .ok (.extinguished, 0) ∧
    fireThenEmbargo = .ok (.extinguished, 0) := ⟨rfl, rfl⟩

private def releasesBeforeInheritance (first second : Forgiveness.Release String) := do
  let book := initialBook price 100 true
  let one ← (first.apply book (day 12) (day 25)).mapError Death.Issue.history
  let two ← (second.apply one.book (day 12) (day 25)).mapError Death.Issue.history
  let death : Death.Event String := ⟨"открытие наследства", price.debtor, day 12, proved 12⟩
  let estate : Death.Estate String String := {
    identified := proved 14, heirs := [⟨"Анна", proved 14, some 100⟩]}
  let r ← death.debtorBalance ⟨price, .debtor, absent, absent⟩ two.book estate "RUB"
    (day 25) (day 25) (fun _ n => n)
  return r.claims

/-- Долг перешёл единственной наследнице. Срок наступил, стоимость наследства
покрывает долг. В обоих расчётах к Анне переходит один и тот же остаток. -/
theorem releaseOrderPreservesHeirClaim :
    let early := waiver "первая" 5
    let late := waiver "вторая" 9
    releasesBeforeInheritance early late = .ok [⟨"Анна", price.creditor, .perform 20⟩] ∧
    releasesBeforeInheritance late early = .ok [⟨"Анна", price.creditor, .perform 20⟩] := ⟨rfl, rfl⟩

private def novel : Key := ⟨"заказ", "написать роман", "автор", "издательство"⟩
private def authorDeath : Death.Event String := ⟨"смерть автора", novel.debtor, day 12, proved 12⟩
private def personalOrder : Death.Bond String := ⟨novel, .debtor, proved 1, absent⟩

private def settleOrder (book : Book String String) (knownThrough : Nat) :=
  authorDeath.personalBook personalOrder book (day 15) (day knownThrough)

private def directBalance (knownThrough : Nat) := do
  let book ← settleOrder (initialBook novel 1 false) knownThrough
  book.remaining novel (day 15) (day knownThrough)

private def repeatedBalance := do
  let first ← settleOrder (initialBook novel 1 false) 20
  let second ← settleOrder first 21
  second.remaining novel (day 15) (day 21)

/-- Дата состояния и все доказательства фиксированы. Новый расчёт и повторное
применение той же записи дают один остаток. -/
theorem replayingDeathPreservesBalance :
    directBalance 20 = .ok 0 ∧ directBalance 21 = .ok 0 ∧
    repeatedBalance = .ok 0 := ⟨rfl, rfl, rfl⟩

private def balanceAfter (base : Book String String) (documents : List (Forgiveness.Release String))
    (target : Key) (cut := day 20) : Except (Damages.Issue String) Nat := do
  let result ← documents.foldlM (init := base) fun (b : Book String String) (a : Forgiveness.Release String) => do
    return (← a.apply b cut cut).book
  result.remaining target cut cut

/-- Включаем суммы, которые вместе превышают долг. Оба порядка ввода
должны давать остаток после двух вычитаний, ограниченный снизу нулём. -/
example : [1, 20, 40, 99].all (fun x => [1, 20, 40, 99].all (fun y =>
    let early := waiver "первая" 5 x
    let late := waiver "вторая" 9 y
    let expected := some (100 - x - y)
    (balanceAfter (initialBook price 100 true) [early, late] price).toOption == expected &&
    (balanceAfter (initialBook price 100 true) [late, early] price).toOption == expected)) = true := rfl

/-- Одинаковая временная отметка двух пересекающихся прощений требует
уточнения порядка, в том числе в момент возникновения долга. -/
example :
    balanceAfter (initialBook price 100 true) [waiver "А" 1, waiver "Б" 1] price = .error .chronology ∧
    balanceAfter (initialBook price 100 true) [waiver "Б" 1, waiver "А" 1] price = .error .chronology := ⟨rfl, rfl⟩

/-- Раннее прощение меняет распределение поздней суммы между издержками и
капиталом. Один и тот же документ в двух выписках учитывается однократно. -/
private def costs : Key := {price with duty := "издержки"}
private def mixedBook : Book String String := {
  duties := (initialBook price 100 true).duties ++ (initialBook costs 30 true).duties}
private def onlyCosts := {waiver "ранняя" 5 20 with
  main := costs, coverage := .sum 20 {principal := costs}}
private def costsAndPrice := {waiver "поздняя" 9 with
  accessories := [costs], coverage := .sum 40 {costs := some costs, principal := price}}
example :
    balanceAfter mixedBook [onlyCosts, costsAndPrice] price = .ok 70 ∧
    balanceAfter mixedBook [costsAndPrice, onlyCosts, costsAndPrice] price = .ok 70 ∧
    balanceAfter mixedBook [costsAndPrice, onlyCosts] costs = .ok 0 := ⟨rfl, rfl, rfl⟩

/-- Полное исполнение капитала служит условием прощения издержек.
После внесения более ранней сделки часть капитала погашена прощением,
поэтому перечисление всей первоначальной суммы уже не выполняет условие. -/
private def paymentBook : Book String String := {mixedBook with records := [
  ⟨price, "перечисление", day 10, .whole, proved 10, .performance (proved 10) (proved 10)⟩]}
private def conditionalCosts := {onlyCosts with
  id := "условное", formation := .signed (day 3) (proved 3), conditionalOnPayment := some (price, day 11)}
example :
    balanceAfter paymentBook [conditionalCosts] costs = .ok 10 ∧
    balanceAfter paymentBook [conditionalCosts, waiver "ранняя скидка" 5] costs = .ok 30 ∧
    balanceAfter paymentBook [waiver "ранняя скидка" 5, conditionalCosts] costs = .ok 30 := ⟨rfl,rfl,rfl⟩

private def shipment : Book String String :=
  let b := initialBook painting 3 true
  {b with duties := b.duties.map fun d =>
    {d with case := {d.case with schedule := {d.case.schedule with paid := [⟨day 11, 1⟩]}}}}

private def partialBan := {embargo with extent := .part ⟨0, 2⟩}
private def severalPaintings (lost : Subsidiary.Portion) := do
  let blocked ← PublicAct.project shipment [partialBan] (day 20) (day 20)
  let result ← {fire with extent := .part lost}.apply blocked.legal (day 20) (day 20)
  return (result.status, result.affected, ← result.inKind)

private def lateBan (lost : Subsidiary.Portion) := do
  let result ← {fire with extent := .part lost}.apply shipment (day 20) (day 20)
  let blocked ← PublicAct.project result.book [partialBan] (day 20) (day 20)
  blocked.performance.remaining painting (day 20) (day 20)

/-- Запрет охватывал первые две вещи. Во время запрета поставили третью.
Пожар мог затронуть обязанность передать только первые две. -/
example :
    severalPaintings ⟨0, 3⟩ = .ok (.extinguished, [⟨0, 2⟩], 0) ∧
    severalPaintings ⟨2, 3⟩ = .ok (.unaffected, [], 2) := ⟨rfl, rfl⟩

example :
    severalPaintings ⟨0, 1⟩ = .ok (.extinguished, [⟨0, 1⟩], 1) ∧
    lateBan ⟨0, 1⟩ = .ok 1 ∧ lateBan ⟨2, 3⟩ = .ok 2 := ⟨rfl, rfl, rfl⟩

/-- Одно событие дважды даёт одну запись. Иная дата смерти под тем же
идентификатором по-прежнему считается противоречием доказательств. -/
private def deathRecords (second : Death.Event String) := do
  let b ← settleOrder (initialBook novel 1 false) 20
  let b ← second.personalBook personalOrder b (day 15) (day 21)
  return b.records.length
example :
    deathRecords authorDeath = .ok 1 ∧
    deathRecords {authorDeath with when := day 13, deathProved := proved 13} =
      .error (.conflictingEntry authorDeath.id) := ⟨rfl, rfl⟩

/-- Личный характер заказа подтверждён позднее самой смерти. Сохранённая
запись становится доказанной в тот же день, что и исходное основание. -/
example : (do
    let bond := {personalOrder with requiresPerson := proved 19, otherwiseInseparable := proved 17}
    let b ← authorDeath.personalBook bond (initialBook novel 1 false) (day 15) (day 21)
    b.remaining novel (day 15) (day 17)) = .ok 0 := rfl

end Obligations.Audit
