import Obligations.ProperRecipient
import Obligations.DesignatedPayment

/-! Один наличный платёж по указанному договору, предложенный конкретному
получателю. Суммы в копейках. Возможна одна дальнейшая передача продавцу
всей суммы или её части в счёт того же долга. Остальные условия исполнения
соблюдены. Одобрение действий представителя и самостоятельные требования
к получателю в данном казусе не рассматриваются. -/

namespace Obligations.RecipientPayment
open ProperRecipient PaymentAllocation DesignatedPayment

variable {Id Party Item : Type} {s : Sales Id Party Item}

structure Tender (s : Sales Id Party Item) where
  contract : Side
  recipient : Party
  proof : Presentation

structure AmountOnDay where
  day : Nat
  amount : Nat
  deriving DecidableEq

structure Onward (initial : AmountOnDay) extends AmountOnDay where
  withinPayment : amount ≤ initial.amount
  afterHandover : initial.day ≤ day

/-- Полномочия квалифицированы для лица, продавца и договора из tender,
на день первоначальной передачи денег. -/
structure Handover (tender : Tender s) where
  cash : AmountOnDay
  authority : Authority
  reachedSeller : Option (Onward cash) := none

variable {t : Tender s}

/-- Если сам кредитор либо надлежащий получатель принял платёж, работает
первая дата. Иначе в счёт долга может пойти сумма, фактически дошедшая
до продавца. Каждой передаче денег должником соответствует одно зачисление. -/
def Handover.creditEvent [DecidableEq Party] (h : Handover t) : Option AmountOnDay :=
  if t.recipient = s.seller ∨ h.authority.bindsCreditor = true then some h.cash
  else h.reachedSeller.map Onward.toAmountOnDay

def Handover.visibleCredit [DecidableEq Party] (h : Handover t) (day : Nat) : Option AmountOnDay :=
  h.creditEvent.bind fun event => if event.day ≤ day then some event else none

def Handover.credited [DecidableEq Party] (h : Handover t) (day : Nat) : Nat :=
  (h.visibleCredit day).elim 0 AmountOnDay.amount

theorem receiptThroughAuthorized [DecidableEq Party] (h : Handover t)
    (proper : t.recipient = s.seller ∨ h.authority.bindsCreditor = true)
    (day : Nat) (received : h.cash.day ≤ day) : h.credited day = h.cash.amount := by
  simp [Handover.credited, Handover.visibleCredit, Handover.creditEvent, proper, received]

theorem onlyWhatReachesSeller [DecidableEq Party] (h : Handover t)
    (stranger : t.recipient ≠ s.seller) (unbound : h.authority.bindsCreditor = false) :
    h.creditEvent = h.reachedSeller.map Onward.toAmountOnDay := by
  simp [Handover.creditEvent, stranger, unbound]

theorem atMostCashHandedOver [DecidableEq Party] (h : Handover t) (day : Nat) :
    h.credited day ≤ h.cash.amount := by
  unfold Handover.credited Handover.visibleCredit Handover.creditEvent
  split
  · simp only [Option.bind]; split <;> simp
  · cases h.reachedSeller with
    | none => simp
    | some forwarded =>
      simp only [Option.map, Option.bind]; split
      · exact forwarded.withinPayment
      · exact Nat.zero_le _

theorem creditMonotone [DecidableEq Party] (h : Handover t) (early late : Nat)
    (ordered : early ≤ late) : h.credited early ≤ h.credited late := by
  unfold Handover.credited Handover.visibleCredit
  cases h.creditEvent with
  | none => simp
  | some e =>
    simp only [Option.bind]
    by_cases already : e.day ≤ early
    · simp [already, Nat.le_trans already ordered]
    · simp [already]

/-- Исходное состояние фиксируется один раз. Всякий срез рассчитывается
из него по дате юридического зачисления. День просмотра не меняет эту дату. -/
structure PaymentFile (t : Tender s) where
  opening : Accounts s
  handover : Handover t

def PaymentFile.asOf [DecidableEq Party] [DecidableEq Id] (f : PaymentFile t)
    (day : Nat) : Except Unresolved (Receipt s) :=
  match f.handover.visibleCredit day with
  | none => .ok ⟨f.opening, 0⟩
  | some event => f.opening.payById (s.contract t.contract).id event.day event.amount

/-- Для распознанного исполнения результат точно совпадает с расчётом
по ст. 319 внутри назначенного договора; второй долг сохраняется. -/
theorem receivedGoesToDesignatedDebt [DecidableEq Party] [DecidableEq Id]
    (f : PaymentFile t) (day : Nat) (e : AmountOnDay) (observed : f.handover.visibleCredit day = some e) :
    let side := t.contract
    let localResult := (f.opening.debt side).settle e.amount (f.opening.charges side).priority
    (f.asOf day).map (fun r => (r.after.debt side, r.after.debt (other side), r.unapplied)) =
      .ok (localResult.remaining, f.opening.debt (other side), localResult.unapplied) := by
  have valid : s.lookup (s.contract t.contract).id = some t.contract := by
    cases t.contract
    · exact (lookupContractIds s).1
    · exact (lookupContractIds s).2
  rw [PaymentFile.asOf, observed]
  exact designatedResult f.opening _ e.day e.amount t.contract valid


private def sales : Sales String String Nat :=
  ⟨"продавец", "покупатель", ⟨"А", 1, 120, 8, .unsecured⟩,
    ⟨"Б", 2, 120, 8, .unsecured⟩, by decide⟩

/-- Получатель принёс документ, внешне похожий на простую доверенность.
Покупатель уже проверил его личность. -/
private def tender : Tender sales where
  contract := .first
  recipient := "получатель"
  proof := { basis := .simplePaperFromAgent, identityProvedOn := some 8 }

private def file (authority : Authority) (forwarded : Option (Onward ⟨8, 10000⟩)) :
    PaymentFile tender :=
  ⟨⟨sales.opening, {}, {}⟩, ⟨⟨8, 10000⟩, authority, forwarded⟩⟩

private def prices (f : PaymentFile tender) (day : Nat) :=
  (f.asOf day).map fun r => r.after.prices.balances

/-- Если покупатель дождался ответа, по состоянию на дни 8–10 он мог
удерживать платёж только по этому основанию. Если он решил передать деньги
сразу фактически управомоченному лицу, долг уменьшается уже в день 8. -/
example :
    let confirmed := { tender.proof with confirmedByCreditorOn := some 11 }
    confirmed.waitExcused 10 (some 8) true = true ∧
    confirmed.waitExcused 11 (some 8) true = false ∧
    prices (file .authorized none) 7 = .ok ⟨12000, 12000⟩ ∧
    prices (file .authorized none) 8 = .ok ⟨2000, 12000⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Три варианта одной передачи. При отсутствии полномочий зачисляем
ровно то, что затем получил продавец в счёт А. При действующих полномочиях
последующая передача продавцу уже зачтённых денег ничего к платежу не добавляет. -/
example :
    let partialForward : Onward ⟨8, 10000⟩ := ⟨⟨12, 6000⟩, by decide, by decide⟩
    let lost := file .unauthorized none
    let recovered := file .unauthorized (some partialForward)
    let proper := file .authorized (some partialForward)
    prices lost 12 = .ok ⟨12000, 12000⟩ ∧
    prices recovered 11 = .ok ⟨12000, 12000⟩ ∧
    prices recovered 12 = .ok ⟨6000, 12000⟩ ∧
    prices proper 12 = .ok ⟨2000, 12000⟩ := ⟨rfl, rfl, rfl, rfl⟩

/-- При предъявленной ранее действовавшей доверенности отсутствие знания
оценивается вместе с тем, должен ли был должник знать о прекращении. -/
example :
    prices (file (.formerPower true .neitherKnewNorShouldHaveKnown) none) 8 = .ok ⟨2000, 12000⟩ ∧
    prices (file (.formerPower true .shouldHaveKnown) none) 8 = .ok ⟨12000, 12000⟩ ∧
    prices (file (.formerPower false .neitherKnewNorShouldHaveKnown) none) 8 = .ok ⟨12000, 12000⟩ :=
  ⟨rfl, rfl, rfl⟩

end Obligations.RecipientPayment
