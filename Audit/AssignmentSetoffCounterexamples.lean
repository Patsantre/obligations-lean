import Obligations.AssignedSetoff

/-! Проверки исправлений по контрпримерам к версии 91d6d71. Даты — дни одного дела, суммы — рубли.
Каждая теорема фиксирует наблюдаемое поведение публичных функций. -/
namespace Obligations.Audit.AssignmentSetoff

open Surety (Moment)
open AssignedSetoff (Basis Case Issue)

private def day (n : Nat) (order := 0) : Moment := ⟨n, order⟩
private def customer := "заказчик"
private def seller := "подрядчик"
private def fund := "фонд"
private def agent := "представитель фонда"
private def rub := Setoff.Subject.money "рубль"

private def deal : ClaimTransfer.Proposal String String := {
  id := "уступка", move := ⟨"цена", customer, seller, fund, day 6⟩
  route := .agreement true true
}

private def letter : ClaimTransfer.Notice String String := {
  deal := deal.id, right := deal.move.right, sender := seller, addressedTo := customer
  namedCreditor := fund, identifiesScope := true, form := .signedPaper
  sent := day 7, delivery := .received (day 10)
}

private abbrev Payment := ClaimTransfer.Posting String String Setoff.Subject

private def price (scope : ClaimTransfer.Portion := .amount 60000) : Case String := {
  contract := "подряд", dueDay := 4
  chain := {base := {
    claim := ⟨"цена", customer, seller, rub, 100000, true, .ordinary⟩
    opening := day 1, completeThrough := day 30, proposal := deal
    scope := {principal := scope}, notices := [letter]
  }}
}

private def paid (c : Case String) (when : Moment) (posting : Payment) : Case String :=
  let base := c.chain.base
  let row := ClaimTransfer.Entry.mk base.claim.id "платёж" when posting
  {c with chain := {c.chain with base := {base with payments := [row]}}}

private def advance (due : Nat) : Security.Installments String String :=
  ⟨"аванс", seller, customer, 3, 50000, [⟨due, 50000⟩], by simp, []⟩

private def otherBook (due : Nat) : Discharge.Book String String :=
  let schedule := Delay.Schedule.ofInstallments "возврат" "просрочка" (advance due) (due + 1) (day 30)
  {duties := [⟨{schedule}, true⟩]}

private def statement (due : Nat) : Setoff.Notice String := {
  id := "зачёт", declarant := customer, recipient := fund, delivery := .received 14
  active := Setoff.Claim.ofInstallments "возврат" "рубль" (advance due)
  passive := (price .whole).price
}

private def suppliedBasis (s : Setoff.Notice String) : Basis String :=
  ⟨"возврат аванса", s.active.target, day 3, true⟩

/-- Остаток цедента, остаток цессионария, встречный долг, сумма зачёта. -/
private def balances (c : Case String) (due : Nat) (s : Setoff.Notice String)
    (earlyScope := AssignedSetoff.EarlyScope.unresolved) (reading := AssignedSetoff.Reading.plenum54) := do
  let some r ← AssignedSetoff.assess c (otherBook due) (suppliedBasis s) s reading (earlyScope := earlyScope) | throw Issue.scope
  let counter ← (r.ledger.remaining s.active.target r.ledger.asOf).mapError Issue.history
  return (r.retained, r.holderRemaining, counter, r.applied)

/-- Расчёт той же книги и того же заявления общим механизмом. Обеим
проверкам передаётся действительный приобретатель. Здесь явно ограничиваем
зачёт уступленной долей. Основание встречного долга возникло до уведомления. -/
private def postOnShare (c : Case String) (due : Nat) (s : Setoff.Notice String) := do
  let some cut := s.delivered | throw Issue.scope
  let (some g, duty) ← (c.snapshot cut).mapError Issue.transfer | throw Issue.scope
  let holder := (← (c.chain.atTime cut).mapError Issue.transfer).account.holder
  let other := otherBook due
  let b := {other with duties := duty :: other.duties}
  let limited := {s with passive := {s.passive with extent := .part g.part}}
  let r ← (Setoff.postAssigned b limited holder cut).mapError Issue.history
  return r.applied s.id

private def paysFund (amount : Nat) (order := 0) :=
  paid price (day 14 order) (.pay ⟨customer, fund, rub, amount, false⟩)

/-- Частичная уступка 60 000 из 100 000. При платеже ровно 60 000 в момент
доставки заявления оба расчёта требуют уточнить порядок. Соседние отметки показывают цену этого выбора. -/
theorem sameTimePaymentAndSetoff :
    let s := statement 8
    balances (paysFund 60000) 8 s = .error (.history .chronology) ∧
    postOnShare (paysFund 60000) 8 s = .error (.history .chronology) ∧
    balances (paysFund 59999) 8 s = .error (.history .chronology) ∧
    balances (paysFund 60000) 8 {s with orderInDay := 1} = .ok (40000, 0, 50000, 0) ∧
    balances (paysFund 60000 1) 8 s = .ok (40000, 10000, 0, 50000) := by
  repeat' first | apply And.intro | rfl

/-- Полная уступка. Законное основание досрочного зачёта задано с 8-го дня,
уведомление об уступке получено на 10-й, заявление о зачёте — на 14-й,
обычный срок — на 20-й. Контроли убирают основание или переносят заявление
на обычный срок. -/
theorem earlySetoffAfterAssignment :
    let c := price .whole
    let normal := statement 20
    let early := {normal with activeEarlyByLaw := some ("установленное законом основание", day 8)}
    let mature := {early with delivery := .received 20}
    balances c 20 early = .error .earlySetoffScope ∧
    balances c 20 early .includesAssignee = .ok (0, 50000, 0, 50000) ∧
    balances c 20 early .originalOnly = .ok (0, 100000, 50000, 0) ∧
    balances c 20 early .includesAssignee .sarbash2016 = .ok (0, 50000, 0, 50000) ∧
    balances c 20 {early with activeEarlyByLaw := some ("основание", day 11)} .includesAssignee .sarbash2016 =
      .ok (0, 100000, 50000, 0) ∧
    balances c 20 {early with limit := some 0} = .ok (0, 100000, 50000, 0) ∧
    postOnShare c 20 early = .ok 50000 ∧
    balances c 20 normal = .ok (0, 100000, 50000, 0) ∧ postOnShare c 20 normal = .ok 0 ∧
    balances c 20 mature .includesAssignee = .ok (0, 50000, 0, 50000) ∧
    balances c 20 mature .originalOnly = .ok (0, 50000, 0, 50000) ∧
    postOnShare c 20 mature = .ok 50000 := by
  repeat' first | apply And.intro | rfl

private def resale (who : String) : ClaimTransfer.Proposal String String := {
  id := "вторая уступка", move := ⟨"цена", customer, fund, who, day 12⟩
  route := .agreement true true
}

private def addDeal (c : Case String) (p : ClaimTransfer.Proposal String String) : Case String :=
  {c with chain := {c.chain with subsequent := [⟨p, none⟩]}}

private def repurchased (notify : Bool) : Case String :=
  let back := resale seller
  let c := addDeal price back
  let again := {letter with
    deal := back.id, sender := fund, namedCreditor := seller
    sent := day 12, delivery := .received (day 13)}
  let base := c.chain.base
  {c with chain := {c.chain with base := {base with notices := if notify then [letter, again] else [letter]}}}

private def ownership (c : Case String) (stamp : Moment) := (c.chain.atTime stamp).map fun s =>
  (s.account.holder, s.account.retained, s.account.holderBalance)

/-- Подрядчик вернул всю уступленную фонду часть. Заказчик платит ему ровно
весь остаток. Сопоставляем два описания платежа и отдельно меняем лишь
доставку письма об обратной уступке. -/
theorem fullPaymentAfterRepurchase :
    let c := repurchased false
    let cash : ClaimTransfer.Payment String Setoff.Subject := ⟨customer, seller, rub, 100000, false⟩
    ownership c (day 14) = .ok (seller, 40000, 60000) ∧
    ownership (paid c (day 15) (.pay cash)) (day 15) = .ok (seller, 0, 0) ∧
    ownership (paid c (day 15) (.pay {cash with quantity := 50000})) (day 15) = .error .paymentAllocation ∧
    ownership (paid c (day 15) (.payAllocated cash 40000)) (day 15) = .ok (seller, 0, 0) ∧
    ownership (paid (repurchased true) (day 15) (.pay cash)) (day 15) = .ok (seller, 0, 0) := by
  repeat' first | apply And.intro | rfl

private def viaAgent (addFailedDeal : Bool) : Case String :=
  let attempt := {resale "банк" with route := .agreement false true}
  let c := if addFailedDeal then addDeal price attempt else price
  paid c (day 15) (.pay ⟨customer, agent, rub, 20000, true⟩)

private def transfers (c : Case String) := (c.chain.transfersAt (day 15)).map fun xs =>
  xs.map (fun x => (x.proposal.id, x.proposal.move.toParty, x.quantity))

private def collections (c : Case String) := (c.chain.atTime (day 15)).map fun s =>
  (s.account.retained, s.account.holderBalance, s.account.discharged, s.collected agent fund)

/-- Добавили только несостоявшуюся сделку фонда с банком. Получатель,
полномочие и сумма платежа остались теми же. Последний столбец — сколько
выписка относит к деньгам у представителя для фонда. -/
theorem failedDealPreservesCollections :
    transfers (viaAgent false) = .ok [(deal.id, fund, 60000)] ∧
    transfers (viaAgent true) = transfers (viaAgent false) ∧
    collections (viaAgent false) = .ok (40000, 40000, 20000, 20000) ∧
    collections (viaAgent true) = .ok (40000, 40000, 20000, 20000) := by
  repeat' first | apply And.intro | rfl

private def forwarded (c : Case String) (toParty : String) (amount : Nat) := Id.run do
  let base := c.chain.base
  let row := ClaimTransfer.Entry.mk base.claim.id "перечисление" (day 16)
    (.forward "платёж" ⟨agent, toParty, rub, amount, false⟩)
  return {c with chain := {c.chain with base := {base with payments := base.payments ++ [row]}}}

private def heldAfter (c : Case String) :=
  (c.chain.atTime (day 16)).map fun s =>
    (s.collected agent fund, s.collected seller fund, s.account.receivedBy fund, s.account.discharged)

/-- Представитель частично передал деньги. Учтены фактический получатель
и предел остатка. Цедент ничего не получал, второго погашения нет. -/
theorem agentRemittancePreservesPrincipal :
    heldAfter (forwarded (viaAgent false) fund 12000) = .ok (8000, 0, 12000, 20000) ∧
    heldAfter (forwarded (viaAgent true) fund 12000) = .ok (8000, 0, 12000, 20000) ∧
    heldAfter (forwarded (viaAgent false) seller 12000) = .error .wrongReceipt ∧
    heldAfter (forwarded (viaAgent true) fund 20001) = .error .unsupportedRemittance := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.AssignmentSetoff
