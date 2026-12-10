import Obligations.Sale
import Obligations.Money

/-! Сарбаш, гл. 2, § 15, с. 82–86. Две цены в одной валюте между теми же
сторонами. У обоих долгов определены даты исполнения. Давность не истекла,
специальной или договорной очередности нет. Платёж уже получен и может быть
зачтён. Проценты, издержки и санкции в остатки цен не входят. -/

namespace Obligations.PaymentAllocation

inductive Security where
  | unsecured
  | penaltyOnly
  | securedOtherwise
  deriving DecidableEq

structure Contract (Id Item : Type) where
  id : Id
  item : Item
  priceRubles : Nat
  dueDay : Nat
  security : Security

structure Sales (Id Party Item : Type) where
  seller : Party
  buyer : Party
  first : Contract Id Item
  second : Contract Id Item
  distinct : first.id ≠ second.id

inductive Side where
  | first
  | second
  deriving DecidableEq

variable {Id Party Item : Type} (s : Sales Id Party Item)

def Sales.contract : Side → Contract Id Item
  | .first => s.first
  | .second => s.second

def Sales.sale (side : Side) : Sale Party Item :=
  let c := s.contract side
  ⟨s.seller, s.buyer, c.item, c.priceRubles⟩

def Sales.lookup [DecidableEq Id] (id : Id) : Option Side :=
  if id = s.first.id then some .first else if id = s.second.id then some .second else none

theorem lookupContractIds [DecidableEq Id] :
    s.lookup s.first.id = some .first ∧ s.lookup s.second.id = some .second := by
  simp [Sales.lookup, Ne.symm s.distinct]

/-- Обе суммы в копейках. -/
structure Amounts where
  first : Nat
  second : Nat
  deriving DecidableEq

def Amounts.total (a : Amounts) := a.first + a.second

/-- Позиция принадлежит определённой паре договоров, включая их идентификаторы. -/
structure Position (s : Sales Id Party Item) where
  balances : Amounts
  withinFirst : balances.first ≤ s.first.priceRubles * 100
  withinSecond : balances.second ≤ s.second.priceRubles * 100

def Sales.opening : Position s :=
  ⟨⟨s.first.priceRubles * 100, s.second.priceRubles * 100⟩, Nat.le_refl _, Nat.le_refl _⟩

def Position.claim {s : Sales Id Party Item} (p : Position s) (side : Side) :
    Option (Obligation Party (SaleAct Item)) :=
  let balance := match side with
    | .first => p.balances.first
    | .second => p.balances.second
  Money.paymentDuty s.buyer s.seller SaleAct.fromKopecks balance

theorem openingClaimIsSalePrice (side : Side) (positive : 0 < (s.contract side).priceRubles) :
    s.opening.claim side = some (s.sale side).payment := by
  cases side <;>
    simp_all [Position.claim, Sales.opening, Sales.sale, Sales.contract, Sale.payment,
      Money.paymentDuty, Nat.ne_of_gt, Nat.mul_ne_zero]

/-- Своевременность сообщения и то, что оно относится к данному платежу,
устанавливаются по обстоятельствам. Фиксированного числа дней здесь нет. -/
inductive Direction (Ref : Type) where
  | atPayment (debt : Ref)
  | promptlyAfter (debt : Ref)
  | late
  | absent

inductive Order where
  | only (side : Side)
  | firstThen (side : Side)
  | proportional
  deriving DecidableEq

/-- При определённых сроках сравниваем даты исполнения, а для двух уже
возникших обязательств без срока — даты возникновения (п. 3 ст. 319.1).
Во втором случае оба находятся в одинаковом положении по срочности. -/
inductive PairTiming where
  | dated (firstDue secondDue : Nat)
  | withoutDeadlines (firstArose secondArose : Nat)

def PairTiming.defaultOrder (times : PairTiming) (firstSecurity secondSecurity : Security)
    (day : Nat) : Order := _root_.Id.run do
  let (first, second) := match times with
    | .dated x y | .withoutDeadlines x y => (x, y)
  if let .dated a b := times then
    if a ≤ day ∧ day < b then return .firstThen .first
    if b ≤ day ∧ day < a then return .firstThen .second
  if firstSecurity ≠ .securedOtherwise ∧ secondSecurity = .securedOtherwise then return .firstThen .first
  if secondSecurity ≠ .securedOtherwise ∧ firstSecurity = .securedOtherwise then return .firstThen .second
  if first < second then return .firstThen .first
  if second < first then return .firstThen .second
  return .proportional

/-- Для двух требований с неистекшей давностью. -/
def datedOrder (firstDue secondDue : Nat) (firstSecurity secondSecurity : Security)
    (day : Nat) (direction : Direction Side) : Order :=
  match direction with
  | .atPayment side | .promptlyAfter side => .only side
  | .late | .absent => (PairTiming.dated firstDue secondDue).defaultOrder firstSecurity secondSecurity day

def Sales.order (day : Nat) (direction : Direction Side) : Order :=
  datedOrder s.first.dueDay s.second.dueDay s.first.security s.second.security day direction

/-- Сумма распределяется ровно один раз. При равенстве приоритетов доли
задают пропорцию остатков до платежа, в том числе после предыдущих платежей. -/
def Order.Allows (order : Order) (before : Amounts) (paid : Nat) (share : Amounts) : Prop :=
  share.first ≤ before.first ∧ share.second ≤ before.second ∧ share.total = paid ∧
    match order with
    | .only .first => share.second = 0
    | .only .second => share.first = 0
    | .firstThen .first => share.first = min paid before.first
    | .firstThen .second => share.second = min paid before.second
    | .proportional => share.first * before.second = share.second * before.first

/-- Из сохранения суммы и отношения долей однозначно следует размер первой
доли. На второй долг приходится остальная часть платежа. -/
theorem proportionalShareForced {before share : Amounts} {paid : Nat}
    (openDebt : 0 < before.total) (allowed : Order.proportional.Allows before paid share) :
    share.first = paid * before.first / before.total := by
  obtain ⟨_, _, used, ratio⟩ := allowed
  have scaled : share.first * before.total = paid * before.first := by
    calc
      share.first * before.total = share.first * before.first + share.first * before.second :=
        Nat.mul_add ..
      _ = share.first * before.first + share.second * before.first := by rw [ratio]
      _ = share.total * before.first := (Nat.add_mul ..).symm
      _ = paid * before.first := by rw [used]
  rw [← scaled, Nat.mul_div_cancel _ openDebt]

structure Posted {s : Sales Id Party Item} (p : Position s) (day : Nat)
    (direction : Direction Side) (paid : Nat) where
  shares : Amounts
  allowed : (s.order day direction).Allows p.balances paid shares

def Posted.after {s : Sales Id Party Item} {p : Position s} {day paid : Nat}
    {direction : Direction Side} (entry : Posted p day direction paid) : Position s where
  balances := ⟨p.balances.first - entry.shares.first, p.balances.second - entry.shares.second⟩
  withinFirst := Nat.le_trans (Nat.sub_le _ _) p.withinFirst
  withinSecond := Nat.le_trans (Nat.sub_le _ _) p.withinSecond

theorem postingConservesMoney {s : Sales Id Party Item} {p : Position s}
    {day paid : Nat} {direction : Direction Side} (entry : Posted p day direction paid) :
    entry.after.balances.total + paid = p.balances.total := by
  obtain ⟨capA, capB, used, _⟩ := entry.allowed
  simp only [Posted.after, Amounts.total] at *
  omega

theorem designatedLeavesOtherUntouched {s : Sales Id Party Item} {p : Position s}
    {day paid : Nat} (side : Side) (entry : Posted p day (.atPayment side) paid) :
    match side with
    | .first => entry.after.balances.second = p.balances.second
    | .second => entry.after.balances.first = p.balances.first := by
  cases side <;> have h := entry.allowed.2.2.2 <;>
    simp_all [Sales.order, datedOrder, Posted.after]

inductive Unresolved where
  | unknownContract
  | exceedsTotal
  | exceedsDesignatedDebt
  | fractionalUnit
  | bothTimeBarredWithoutDesignation
  | claimNotYetArisen
  deriving DecidableEq

/-- Конструктивный расчёт по статье. Для неделимой учётной единицы явно
сообщаем о дробной доле. Избыток над назначенным долгом требует своего
основания. Кредитор здесь не получает права переназначить избыток. -/
def Order.allocate (order : Order) (b : Amounts) (paid : Nat) :
    Except Unresolved {shares : Amounts // order.Allows b paid shares} := by
  if tooMuch : b.total < paid then exact .error .exceedsTotal
  else
    have within : paid ≤ b.first + b.second := Nat.le_of_not_gt tooMuch
    cases order with
    | only side =>
      cases side with
      | first =>
        if cap : paid ≤ b.first then
          exact .ok ⟨⟨paid, 0⟩, ⟨cap, Nat.zero_le _, rfl, rfl⟩⟩
        else exact .error .exceedsDesignatedDebt
      | second =>
        if cap : paid ≤ b.second then
          exact .ok ⟨⟨0, paid⟩, ⟨Nat.zero_le _, cap, Nat.zero_add _, rfl⟩⟩
        else exact .error .exceedsDesignatedDebt
    | firstThen side =>
      cases side with
      | first =>
        let x := min paid b.first
        exact .ok ⟨⟨x, paid - x⟩, by
          change x ≤ b.first ∧ paid - x ≤ b.second ∧ x + (paid - x) = paid ∧ x = _
          dsimp only [x] at *; omega⟩
      | second =>
        let y := min paid b.second
        exact .ok ⟨⟨paid - y, y⟩, by
          change paid - y ≤ b.first ∧ y ≤ b.second ∧ (paid - y) + y = paid ∧ y = _
          dsimp only [y] at *; omega⟩
    | proportional =>
      let x := paid * b.first / b.total
      let y := paid - x
      if valid : x ≤ b.first ∧ y ≤ b.second ∧ x + y = paid ∧ x * b.second = y * b.first then
        exact .ok ⟨⟨x, y⟩, valid⟩
      else exact .error .fractionalUnit

/-- Часть поступления сверх суммы, которую можно зачислить по выбранной
очерёдности, остаётся отдельно. Одна копейка не может попасть в оба периода. -/
structure Distribution (before : Amounts) (paid : Nat) where
  shares : Amounts
  unapplied : Nat
  withinFirst : shares.first ≤ before.first
  withinSecond : shares.second ≤ before.second
  accountedFor : shares.total + unapplied = paid

def Order.credit (order : Order) (b : Amounts) (paid : Nat) :
    Except Unresolved (Distribution b paid) := do
  let room := match order with
    | .only .first => b.first
    | .only .second => b.second
    | _ => b.total
  let used := min paid room
  let part ← order.allocate b used
  return ⟨part.val, paid - used, part.property.1, part.property.2.1, by
    rw [part.property.2.2.1]
    have h : used ≤ paid := Nat.min_le_left ..
    omega⟩

/-- Распределение между двумя существующими однородными требованиями,
включая требования из одного основания. Иного порядка по закону или
соглашению нет. Истечение давности для каждого требования установлено
на дату платежа. При своевременном назначении действует воля должника.
Пункт 41 Пленума № 54 даёт правило для случая, когда сроки различаются.
Если истекли оба, автоматический расчёт без назначения здесь заканчивается. -/
def PairTiming.credit (times : PairTiming) (firstSecurity secondSecurity : Security)
    (expired : Side → Bool) (day : Nat) (direction : Direction Side) (b : Amounts) (paid : Nat) :
    Except Unresolved (Distribution b paid) := do
  if let .withoutDeadlines a c := times then
    if day < a ∨ day < c then throw .claimNotYetArisen
  let order ← match direction with
    | .atPayment side | .promptlyAfter side => pure (Order.only side)
    | .late | .absent =>
      match expired .first, expired .second with
      | true, false => pure (.only .second)
      | false, true => pure (.only .first)
      | true, true => throw .bothTimeBarredWithoutDesignation
      | false, false => pure (times.defaultOrder firstSecurity secondSecurity day)
  order.credit b paid

def Position.post {s : Sales Id Party Item} (p : Position s) (day : Nat)
    (direction : Direction Side) (paid : Nat) : Except Unresolved (Posted p day direction paid) := do
  let shares ← (s.order day direction).allocate p.balances paid
  return ⟨shares.val, shares.property⟩

/-- В платёжном документе должник указывает номер договора. После проверки
номера зачисляем платёж и получаем позицию для следующего расчёта. -/
def Position.postById [DecidableEq Id] {s : Sales Id Party Item} (p : Position s)
    (day : Nat) (notice : Direction Id) (paid : Nat) : Except Unresolved (Position s) := do
  let resolve := fun id => (s.lookup id).elim (.error Unresolved.unknownContract) Except.ok
  let direction ← match notice with
    | .atPayment id => Direction.atPayment <$> resolve id
    | .promptlyAfter id => Direction.promptlyAfter <$> resolve id
    | .absent => pure .absent
    | .late => pure .late
  let entry ← p.post day direction paid
  return entry.after

end Obligations.PaymentAllocation
