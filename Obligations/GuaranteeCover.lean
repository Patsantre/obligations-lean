import Obligations.IndependentGuarantee

/-! Сарбаш, гл. 3, § 24, с. 195–197. Распределение расходов между
гарантом и принципалом по ст. 379 в деле о денежной гарантии. -/
namespace Obligations.IndependentGuarantee.Cover
open Surety (Moment)
variable {Key Party : Type}

/-- Условие относится к соответствующей части одной фактической выплаты. -/
inductive Share where
  | none | full | upTo (limit : Nat)
  deriving DecidableEq

def Share.amount (rule : Share) (payment : Nat) : Nat :=
  match rule with
  | .none => 0
  | .full => payment
  | .upTo n => min n payment

theorem Share.withinPayment (rule : Share) (n : Nat) : rule.amount n ≤ n := by
  cases rule <;> simp [amount, Nat.min_le_right]

structure Rules where
  proper : Share := .full
  irregular : Share := .none
  ownLiability : Share := .none

/-- Стороны, объём и момент действия условия о покрытии установлены.
Условие применяется к выплатам с effectiveAt включительно. -/
structure Agreement (Key Party : Type) where
  guarantee : Key
  principal : Party
  guarantor : Party
  effectiveAt : Moment
  rules : Rules

def Agreement.applies [DecidableEq Key] [DecidableEq Party] (a : Agreement Key Party)
    (g : Terms Key Party) (paidAt : Moment) : Bool :=
  a.guarantee = g.id && a.principal = g.principal && a.guarantor = g.guarantor && !paidAt.before a.effectiveAt

structure Parts where
  proper : Nat
  byAgreement : Nat
  byConsent : Nat
  deriving DecidableEq

/-- Разовое согласие с пределом на весь платёж. Одна и та же часть
отклонения, покрытая договором и согласием, учитывается один раз. -/
def Rules.performance (r : Rules) (paid conforms consentLimit : Nat) : Parts :=
  let proper := min paid conforms
  let agreed := r.irregular.amount (paid - proper)
  let permitted := min paid consentLimit - proper
  ⟨r.proper.amount proper, agreed, permitted - agreed⟩

theorem performanceWithinPayment (r : Rules) (paid conforms permission : Nat) :
    let parts := r.performance paid conforms permission
    parts.proper + parts.byAgreement + parts.byConsent ≤ paid := by
  have hp := r.proper.withinPayment (min paid conforms)
  have hi := r.irregular.withinPayment (paid - min paid conforms)
  dsimp [Rules.performance]
  omega

theorem ordinaryCover (paid conforms : Nat) :
    ({} : Rules).performance paid conforms 0 = ⟨min paid conforms,0,0⟩ := by
  simp [Rules.performance, Share.amount]

theorem bankBearsRisk (paid conforms : Nat) :
    ({proper := .none} : Rules).performance paid conforms 0 = ⟨0,0,0⟩ := by
  simp [Rules.performance, Share.amount]

/-- Фактическое возмещение бенефициару за собственное нарушение гаранта.
Эта запись используется также при определении остатка по ст. 377. -/
structure Receipt (Key Party : Type) where
  guarantee : Key
  demand : Key
  beneficiary : Party
  cash : Key
  atTime : Moment
  amount : Nat
  /-- Установлен эффект для права бенефициара с учётом получателя,
  уступки и основания выплаты. Для частичного погашения выделяют его сумму. -/
  discharges : Option Bool
  deriving DecidableEq

structure Settlement (Key Party : Type) where
  payer : Party
  receipt : Receipt Key Party
  deriving DecidableEq

/-- Отдельное волеизъявление именно о выплате собственной ответственности.
payment — идентификатор банковской проводки в данном деле. -/
structure Consent (Key Party : Type) where
  guarantee : Key
  guarantor : Party
  principal : Party
  payment : Key
  givenAt : Moment
  limit : Nat

/-- Фактический возврат банку в счёт определённого расхода по ст. 377. -/
structure Refund (Key : Type) where
  payment : Key
  atTime : Moment
  amount : Nat
  deriving DecidableEq

structure Account (Key Party : Type) where
  agreement : Option (Agreement Key Party) := none
  settlements : List (Key × Settlement Key Party) := []
  consents : List (Consent Key Party) := []
  refunds : List (Key × Refund Key) := []

def Account.rulesAt [DecidableEq Key] [DecidableEq Party] (a : Account Key Party)
    (g : Terms Key Party) (atTime : Moment) : Rules :=
  match a.agreement with
  | some contract => if contract.applies g atTime then contract.rules else {}
  | none => {}

inductive Issue where | conflictingRecord | title | refund deriving DecidableEq

private def distinct [DecidableEq Key] [DecidableEq V] (xs : List (Key × V)) :
    Except Issue (List (Key × V)) := do
  let mut seen := []
  for (id,row) in xs do
    if let some prior := seen.lookup id then
      if prior != row then throw .conflictingRecord
    else seen := (id,row) :: seen
  return seen

structure LiabilityBalance where
  paid : Nat := 0
  allowed : Nat := 0
  refunded : Nat := 0
  due : Nat := 0
  deriving DecidableEq

/-- За начисленные проценты запись об оплате не создаётся. Запись
о выплате за счёт третьего лица сама по себе не подтверждает расход банка. -/
def Account.liability [DecidableEq Key] [DecidableEq Party] (a : Account Key Party)
    (g : Terms Key Party) (cash : Key) (asOf : Moment) : Except Issue LiabilityBalance := do
  let entries ← distinct (a.settlements.filter fun x => !asOf.before x.2.receipt.atTime &&
    x.2.receipt.guarantee = g.id && x.2.receipt.cash = cash)
  let refunds ← distinct (a.refunds.filter fun x => !asOf.before x.2.atTime && x.2.amount > 0)
  for (_,row) in refunds do
    let some expense := entries.lookup row.payment | throw .refund
    if row.atTime.before expense.receipt.atTime || expense.receipt.amount = 0 || expense.payer != g.guarantor ||
        expense.receipt.discharges != some true then throw .refund
  let mut balance : LiabilityBalance := {}
  for (id,expense) in entries do
    let r := expense.receipt
    if expense.payer != g.guarantor || r.discharges = some false || r.amount = 0 then continue
    let paidBack := refunds.foldl (fun n x => if x.2.payment = id then n + x.2.amount else n) 0
    let agreement := ((a.rulesAt g r.atTime).ownLiability).amount r.amount
    let specific := a.consents.foldl (fun n c =>
      if c.guarantee = g.id && c.guarantor = g.guarantor && c.principal = g.principal &&
        c.payment = id && !asOf.before c.givenAt then max n c.limit else n) 0
    let allowed := max agreement (min specific r.amount)
    if r.discharges.isNone then throw .title
    if paidBack > r.amount then throw .refund
    balance := ⟨balance.paid + r.amount, balance.allowed + allowed, balance.refunded + paidBack,
      balance.due + (allowed - paidBack)⟩
  return balance

end Obligations.IndependentGuarantee.Cover
