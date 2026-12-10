import Obligations.DesignatedPayment

/-! Сарбаш, гл. 2, § 3, с. 42–43. Бремя конкретного расхода на исполнение
или его принятие. Разъяснения об обычных и дополнительных расходах —
п. 9 постановления Пленума ВС РФ от 22.11.2016 № 54. -/

namespace Obligations.PerformanceCosts

inductive Role where
  | debtor
  | creditor
  deriving DecidableEq

inductive Expense where
  | performing
  | accepting
  | extraPerformanceCausedByCreditor
  | extraAcceptanceCausedByDebtor

inductive Source where
  | statute
  | otherLegalAct
  | contract
  | natureOfDuty
  | custom
  | otherUsualRequirement

/-- По данной статье расходов уже установлено применимое условие либо
проверено отсутствие специального распределения. -/
inductive Basis where
  | generalRule
  | assigned (source : Source) (bearer : Role)

def bearer (expense : Expense) (basis : Basis := .generalRule) : Role :=
  match basis with
  | .assigned _ who => who
  | .generalRule =>
    match expense with
    | .performing | .extraAcceptanceCausedByDebtor => .debtor
    | .accepting | .extraPerformanceCausedByCreditor => .creditor

def bearsExpense {Party Act : Type} (duty : Obligation Party Act) (expense : Expense)
    (basis : Basis := .generalRule) : Party :=
  match bearer expense basis with
  | .debtor => duty.debtor
  | .creditor => duty.creditor

/-- Доставка входит в обязанность продавца. Дополнительные расходы
возникли из-за покупателя, который изменил место исполнения.
Если законно согласовано иное распределение, действует это условие. -/
theorem deliveryCosts {Party Item : Type} (s : Sale Party Item) :
    bearsExpense s.delivery .performing = s.seller ∧
    bearsExpense s.delivery .accepting = s.buyer ∧
    bearsExpense s.delivery .extraPerformanceCausedByCreditor = s.buyer ∧
    bearsExpense s.delivery .extraAcceptanceCausedByDebtor = s.seller ∧
    bearsExpense s.delivery .performing (.assigned .contract .creditor) = s.buyer :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Типичный перевод с отдельной комиссией банка отправителя. Уже установлено,
сколько получено продавцом в счёт долга. Комиссия уплачена банку отдельно
самим покупателем и по условиям казуса лежит на нём. Суммы в копейках. -/
structure Transfer where
  receivedBySeller : Nat
  senderBankFee : Nat

def Transfer.debited (t : Transfer) := t.receivedBySeller + t.senderBankFee

open DesignatedPayment PaymentAllocation

def Transfer.post [DecidableEq IdType] {s : Sales IdType Party Item}
    (t : Transfer) (a : Accounts s) (contract : IdType) (day : Nat) :=
  a.payById contract day t.receivedBySeller

/-- Сумма банковского списания меняется на величину комиссии. По обоим
договорам расчёт требований остаётся тем же, если продавец получил ту же сумму. -/
theorem separatelyPaidFee [DecidableEq IdType] {s : Sales IdType Party Item}
    (a : Accounts s) (side : Side) (day received fee : Nat) :
    let contract := (s.contract side).id
    let t : Transfer := ⟨received, fee⟩
    bearsExpense (s.sale side).payment .performing = s.buyer ∧
    t.debited = received + fee ∧ t.post a contract day = a.payById contract day received :=
  ⟨rfl, rfl, rfl⟩

/-- Банк списал 102 рубля, продавцу перечислены 100. Цена по А — 120 рублей,
издержки по получению исполнения — 20, проценты за пользование — 30.
По А остаются 70 рублей цены. По Б сохраняются все 120. -/
example :
    let sales : Sales Nat String Nat := ⟨"продавец", "покупатель",
      ⟨1, 17, 120, 8, .unsecured⟩, ⟨2, 17, 120, 8, .unsecured⟩, by decide⟩
    let a : Accounts sales := ⟨sales.opening, { costs := 2000, useInterest := 3000 }, {}⟩
    let transfer : Transfer := ⟨10000, 200⟩
    transfer.debited = 10200 ∧ (transfer.post a 1 10).map (fun r => r.after.prices.balances)
      = .ok ⟨7000, 12000⟩ := ⟨rfl, rfl⟩

end Obligations.PerformanceCosts
