import Obligations.SubstitutePerformance
import Obligations.SolidaryCreditors

/-! Сарбаш, гл. 2, § 24, с. 104–111. Обычный депозит по ст. 327,
без специального режима банкротства. Предмет, сумма и компетенция установлены.
Текущая редакция различает обычный депозит и нотариальное эскроу. -/

namespace Obligations.Deposit
open SubstitutePerformance

structure Obstacles where
  cannotPerformBecauseOfFactsBelow : Bool := false
  creditorAndAuthorizedRecipientAbsentAtPlace : Bool := false
  creditorIncapable : Bool := false
  withoutRepresentative : Bool := false
  obviouslyUncertainCreditor : Bool := false
  evasionOrOtherCreditorDelay : Bool := false

def Obstacles.ground (o : Obstacles) : DepositGround :=
  if !o.cannotPerformBecauseOfFactsBelow then .none
  else if o.creditorAndAuthorizedRecipientAbsentAtPlace then .creditorAbsentAtPlace
  else if o.creditorIncapable && o.withoutRepresentative then .incapableWithoutRepresentative
  else if o.obviouslyUncertainCreditor then .uncertainCreditor
  else if o.evasionOrOtherCreditorDelay then .creditorInDelay
  else .none

inductive Venue where
  | notary | court (authorizedByStatute : Bool)
  deriving DecidableEq

inductive Asset where
  | money | security | otherMovable | other
  deriving DecidableEq

inductive Edition where
  | book2016 | sinceJune2018
  deriving DecidableEq

inductive Basis where
  | legal (facts : Obstacles)
  | contractualClause
  | jointEscrowApplication

inductive Route where
  | ordinaryDeposit | escrow | noBasisHere
  deriving DecidableEq

def route (edition : Edition) (asset : Asset) (venue : Venue) (basis : Basis) : Route :=
  match basis with
  | .legal facts =>
      if (asset = .money ∨ asset = .security) ∧ venue ≠ .court false ∧ facts.ground ≠ .none
      then .ordinaryDeposit else .noBasisHere
  | .contractualClause =>
      if edition = .book2016 ∧ venue = .notary ∧ (asset = .money ∨ asset = .security)
      then .ordinaryDeposit else .noBasisHere
  | .jointEscrowApplication =>
      if edition = .sinceJune2018 ∧ venue = .notary ∧ asset ≠ .other
      then .escrow else .noBasisHere

inductive Phase (lodgedOn : Nat) where
  | held | creditorApplied | debtorApplied | disputed
  | collected (day : Nat) (afterLodging : lodgedOn ≤ day)
  | returned (day : Nat) (afterLodging : lodgedOn ≤ day)

inductive Event where
  | notifyCreditor | creditorAsks | debtorAsks | payCreditor | refundDebtor
  deriving DecidableEq

inductive Issue where
  | beforeLastEvent | alreadyPaidOut | noApplication | creditorHasApplied | competingRequests
  deriving DecidableEq

/-- Фактически принятый обычный депозит. Номинал — денежная сумма или
количество однородных ценных бумаг. Даты событий идут в порядке совершения. -/
structure Entry (asset : Asset) (venue : Venue) (lodgedOn : Nat) where
  private mk ::
  edition : Edition
  principal : Nat
  lastDay : Nat
  ordered : lodgedOn ≤ lastDay
  notified : Bool
  phase : Phase lodgedOn

def lodge (edition : Edition) (asset : Asset) (venue : Venue) (basis : Basis)
    (day principal : Nat) : Option (Entry asset venue day) :=
  if route edition asset venue basis = .ordinaryDeposit
  then some ⟨edition, principal, day, Nat.le_refl _, false, .held⟩ else none

variable {asset : Asset} {venue : Venue} {lodgedOn : Nat}

/-- Выдача предполагает обращение получателя. В изложении книги должник может потребовать
возврата до самой выдачи. В позднейшем режиме для нотариуса применяется п. 55 Пленума № 54. Конкурирующие заявления с неустановленным приоритетом
требуют отдельного решения. Заявление само по себе деньги не перемещает. -/
def Entry.step (d : Entry asset venue lodgedOn) (day : Nat) (event : Event) :
    Except Issue (Entry asset venue lodgedOn) := do
  if h : d.lastDay ≤ day then
    let valid := Nat.le_trans d.ordered h
    let atDay : Entry asset venue lodgedOn := {d with lastDay := day, ordered := valid}
    if event = .notifyCreditor then return {atDay with notified := true}
    let phase ← match d.phase, event with
    | .collected .., _ | .returned .., _ => throw .alreadyPaidOut
    | .held, .creditorAsks | .creditorApplied, .creditorAsks => pure .creditorApplied
    | .held, .debtorAsks | .debtorApplied, .debtorAsks => pure .debtorApplied
    | .creditorApplied, .debtorAsks =>
        if d.edition = .book2016 then pure .debtorApplied
        else if venue = .notary then throw .creditorHasApplied else pure .disputed
    | .debtorApplied, .creditorAsks =>
        if d.edition = .book2016 then pure .debtorApplied
        else pure (if venue = .notary then .creditorApplied else .disputed)
    | .disputed, _ => throw .competingRequests
    | .creditorApplied, .refundDebtor =>
        throw (if venue = .notary then .creditorHasApplied else .noApplication)
    | .creditorApplied, .payCreditor => pure (.collected day valid)
    | .debtorApplied, .refundDebtor => pure (.returned day valid)
    | _, _ => throw .noApplication
    return {atDay with phase}
  else throw .beforeLastEvent

def Entry.outcome (d : Entry asset venue lodgedOn) : DepositOutcome lodgedOn :=
  match d.phase with
  | .collected day h => .collected day h
  | .returned day h => .lawfullyReturned day h
  | _ => .held

def Entry.credited (d : Entry asset venue lodgedOn) (asOf : Nat) : Nat :=
  if d.outcome.creditVisible asOf then d.principal else 0

theorem creditFromLodging (d : Entry asset venue lodgedOn) (day : Nat)
    (held : d.outcome = .held) (afterLodging : lodgedOn ≤ day) :
    d.credited day = d.principal := by
  simp [Entry.credited, held, DepositOutcome.creditVisible, afterLodging]

theorem actualReturnCancelsCredit (d : Entry asset venue lodgedOn) (day refundDay : Nat)
    (ordered : lodgedOn ≤ refundDay)
    (returned : d.outcome = .lawfullyReturned refundDay ordered) (now : refundDay ≤ day) :
    d.credited day = 0 := by
  simp [Entry.credited, returned, DepositOutcome.creditVisible, Nat.not_lt.mpr now]

inductive Payee where
  | creditor | debtor
  deriving DecidableEq

inductive IncomeReading where | legalRule | sarbashProposal deriving DecidableEq

/-- Получатель начисленного дохода. Для нотариального депозита кредитор,
получивший исполнение, имеет право и на доход (п. 56 Пленума № 54).
Для возврата должнику основание — п. 3 ст. 327. На с. 110 Сарбаш
предлагает выплачивать доход кредитору и по судебному депозиту. -/
def Entry.incomePaidTo (d : Entry asset venue lodgedOn) (asOf income : Nat)
    (reading := IncomeReading.legalRule) : Option (Payee × Nat) :=
  match d.phase with
  | .collected day _ =>
    let awarded := reading == .sarbashProposal || (d.edition == .sinceJune2018 && venue == .notary)
    if day ≤ asOf && awarded then some (.creditor, income) else none
  | .returned day _ => if day ≤ asOf then some (.debtor, income) else none
  | _ => none

/-- Одна цена уже переданной вещи. Остальные условия срока, места,
надлежащего исполнения и допустимости платежа установлены. Отдельное
основание прекращения (например, прощение) оценивается на дату среза. -/
def Entry.priceClaim {Party Item : Type} (d : Entry .money venue lodgedOn) (s : Sale Party Item)
    (_withinPrice : d.principal ≤ s.priceRubles) (asOf : Nat) (otherwiseDischarged : Bool := false) :
    Option (Obligation Party (SaleAct Item)) :=
  if otherwiseDischarged then none else
    Money.paymentDuty s.payment.debtor s.payment.creditor SaleAct.pay (s.priceRubles - d.credited asOf)

/-- Условие о полной своевременной оплате уже переданного товара.
Единственным источником платежа за него здесь служит данный депозит. -/
def Entry.priceCondition {Party Item : Type} (d : Entry .money venue lodgedOn) (s : Sale Party Item)
    (deadline asOf : Nat) : Bool :=
  decide (lodgedOn ≤ deadline ∧ s.priceRubles ≤ d.credited asOf)

/-- Тот же депозит в счёт солидарного денежного требования. Базовый остаток
взят перед внесением; между внесением и срезом иных платежей нет. До выдачи
денег из депозита указать получившего их сокредитора ещё нельзя. После выдачи
его личность установлена, и распределять можно именно выданную сумму. -/
def Entry.groupPosition {n face : Nat} (d : Entry .money venue lodgedOn)
    (opening : SolidaryCreditors.External n face) (_within : d.principal ≤ opening.remaining)
    (asOf : Nat) (identifiedOnCollection : Fin n) : Nat × Option (SolidaryCreditors.Receipt n) :=
  let receipt := match d.phase with
    | .collected day _ =>
        if day ≤ asOf then some ⟨identifiedOnCollection, d.principal⟩ else none
    | _ => none
  (opening.remaining - d.credited asOf, receipt)

end Obligations.Deposit
