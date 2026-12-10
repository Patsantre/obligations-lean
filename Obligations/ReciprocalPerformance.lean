import Obligations.ConditionalPerformance
import Obligations.Sale

/-! Сарбаш, гл. 2, § 26, с. 114–119. Каждой единице надлежащего
предоставления соответствует согласованная цена. Деньги — в одной
выбранной единице. У продавца учитываются целые единицы товара. -/
namespace Obligations.ReciprocalPerformance
open PerformanceTerm UnilateralExercise

inductive Side where
  | provider | customer
  deriving DecidableEq

def Side.other : Side → Side
  | .provider => .customer | .customer => .provider

structure Exchange (Party Act : Type) where
  provider : Party
  customer : Party
  count : Nat
  unitPrice : Nat
  positiveCount : 0 < count
  positivePrice : 0 < unitPrice
  provide : Nat → Act
  pay : Nat → Act

variable {Party Act Item : Type} (s : Exchange Party Act)

def Exchange.ofSale (sale : Sale Party (Item × Nat)) (unitPrice : Nat)
    (units : 0 < sale.item.2) (positive : 0 < unitPrice)
    (_priceMatches : sale.priceRubles = sale.item.2 * unitPrice) : Exchange Party (SaleAct (Item × Nat)) :=
  ⟨sale.seller, sale.buyer, sale.item.2, unitPrice, units, positive,
    fun n => .transferOwnership (sale.item.1, n), SaleAct.pay⟩

def Exchange.total : Side → Nat
  | .provider => s.count | .customer => s.count * s.unitPrice

def Exchange.value (side : Side) (qty : Nat) : Nat :=
  match side with
  | .provider => qty * s.unitPrice | .customer => qty

def Exchange.party : Side → Party
  | .provider => s.provider | .customer => s.customer

def Exchange.obligation (side : Side) (qty : Nat) : Obligation Party Act :=
  ⟨s.party side, s.party side.other, .perform (match side with
    | .provider => s.provide qty | .customer => s.pay qty)⟩

structure Receipt where
  side : Side
  day : Nat
  qty : Nat

/-- Каждое фактически зачтённое исполнение вводится один раз. Предложения
исполнить и отгрузки, надлежаще отклонённые кредитором, в журнал не входят. -/
abbrev Journal := List Receipt

def supplied (journal : Journal) (side : Side) (day : Nat) : Nat :=
  min (s.total side) (journal.foldl (fun total r =>
    if r.side = side ∧ r.day ≤ day then total + r.qty else total) 0)

def remaining (journal : Journal) (side : Side) (day : Nat) : Nat :=
  s.total side - supplied s journal side day

def fullDay (journal : Journal) (side : Side) (asOf : Nat) : Option Nat :=
  journal.foldl (fun earliest r =>
    if r.side = side ∧ r.day ≤ asOf ∧ supplied s journal side r.day = s.total side
    then some (earliest.elim r.day (min r.day)) else earliest) none

inductive Deadline where
  | agreed (term : Term)
  | conditioned (condition : ConditionalPerformance.Condition) (time : Allowance)
  | afterFullCounterperformance (time : Allowance)

def Deadline.period (terms : Deadline) (journal : Journal) (side : Side)
    (calendar : Calendar) (asOf : Nat) : Except ConditionalPerformance.Issue Schedule :=
  match terms with
  | .agreed term => .ok (term.schedule calendar asOf)
  | .conditioned c time => ConditionalPerformance.schedule c time calendar asOf
  | .afterFullCounterperformance time =>
      .ok ((Term.afterEvent ⟨fullDay s journal side.other asOf, none⟩ time).schedule calendar asOf)

inductive Relation where
  | exchange | creditorCooperation
  deriving DecidableEq

inductive Scope where
  | proportional | untilFull | restricted (maxQty : Nat) | excluded
  deriving DecidableEq

inductive Measure where
  | suspend | refuse
  deriving DecidableEq

/-- Специальное правило квалифицировано для стороны и заявленной меры.
Оговорка о приостановлении может отличаться от условия об отказе. -/
structure Terms where
  deadline : Side → Deadline
  calendar : Calendar := {}
  relation : Relation := .exchange
  scope : Side → Measure → Scope := fun _ _ => .proportional
  courtWithoutOwnPerformance : Side → Bool := fun _ => false

/-- Обстоятельства, очевидно свидетельствующие о будущем непредоставлении
указанного объёма к сроку. Денежная величина берётся для покупателя,
количество товара — для продавца. При устранении риска указывается дата. -/
structure Forecast where
  performer : Side
  knownOn : Nat
  threatenedQty : Nat
  clearedOn : Option Nat := none
  warnBy : Nat
  reasonablePeriod : knownOn ≤ warnBy
  warning : Delivery := .undelivered

inductive Warning where
  | unnecessary | pending (deadline : Nat) | timely | late
  deriving DecidableEq

def Forecast.warningAt (f : Forecast) (day : Nat) : Warning :=
  if f.warning.day.any (fun d => f.knownOn ≤ d && d ≤ day && d ≤ f.warnBy) then .timely
  else if day ≤ f.warnBy then .pending f.warnBy else .late

inductive Issue where
  | creditorDelayRules | indivisibleRemainder | warningEffectUnresolved | excessiveDeclaration
  | deadlineCondition (reason : ConditionalPerformance.Issue)
  deriving DecidableEq

structure Protection where
  qty : Nat
  warning : Warning := .unnecessary
  deriving DecidableEq

/-- Объём собственного неисполненного предоставления, соответствующий
стоимости недостающего встречного. Для части неделимой единицы нужно
определить допустимое действие по условиям дела. -/
private def proportion (side : Side) (ownLeft value : Nat) : Except Issue Nat :=
  if s.value side ownLeft ≤ value then .ok ownLeft else
  match side with
  | .customer => .ok value
  | .provider =>
    if value % s.unitPrice = 0 then .ok (value / s.unitPrice) else .error .indivisibleRemainder

def protection (t : Terms) (journal : Journal) (actor : Side) (measure : Measure)
    (risk : Option Forecast) (day : Nat) (limitTo : Option Nat := none) : Except Issue Protection := do
  if t.relation = .creditorCooperation then throw .creditorDelayRules
  let scope := t.scope actor measure
  let left := remaining s journal actor day
  let own := limitTo.elim left (min left)
  let other := actor.other
  let missing := remaining s journal other day
  if own = 0 ∨ missing = 0 ∨ scope = .excluded then return ⟨0, .unnecessary⟩
  let schedule ← ((t.deadline other).period s journal other t.calendar day).mapError Issue.deadlineCondition
  let .determined w := schedule
    | return ⟨0, .unnecessary⟩
  let (qty, warning) := if w.last < day then (missing, Warning.unnecessary)
    else match risk with
      | some f => if f.performer = other && f.knownOn ≤ day && !f.clearedOn.any (· ≤ day)
          then (min missing f.threatenedQty, f.warningAt day) else (0, .unnecessary)
      | none => (0, .unnecessary)
  if qty = 0 then return ⟨0, .unnecessary⟩
  let allowed ← match scope with
    | .untilFull => pure own
    | .excluded => pure 0
    | .proportional => proportion s actor own (s.value other qty)
    | .restricted cap => proportion s actor (min own cap) (s.value other qty)
  return ⟨allowed, warning⟩

/-- В казусе решение стороны действует по доставке уведомления. Проверяем
право на эту дату. Приостановление продолжается в пределах сохраняющегося
основания. Последующий срез отказа показывает объём уже состоявшегося
отказа. Новых соглашений, подтверждения договора и обратных передач нет. -/
def exercised (t : Terms) (journal : Journal) (actor : Side) (measure : Measure)
    (risk : Option Forecast) (notice : Delivery) (qty asOf : Nat) :
    Except Issue Nat := do
  let some received := notice.day | return 0
  if asOf < received ∨ qty = 0 then return 0
  let initial ← protection s t journal actor measure risk received (some qty)
  if initial.qty = 0 then return 0
  if initial.qty < qty then throw .excessiveDeclaration
  if initial.warning != .unnecessary && initial.warning != .timely then throw .warningEffectUnresolved
  if measure = .refuse then return qty
  -- Если единственное предвидимое препятствие отпало до просрочки, для
  -- нового нарушения потребуется новое решение о приостановлении.
  if initial.warning = .timely then
    if let some cleared := risk.bind Forecast.clearedOn then
      if cleared ≤ asOf then
        let schedule ← ((t.deadline actor.other).period s journal actor.other t.calendar cleared).mapError
          Issue.deadlineCondition
        let .determined w := schedule | return 0
        if cleared ≤ w.last then return 0
  let now ← protection s t journal actor measure risk asOf (some qty)
  return min qty now.qty

/-- Факты для п. 58 Пленума № 54. Незначительность собственного
неисполнения устанавливает суд. Количество выражено в единицах истца. -/
structure CourtFacts where
  disputeAboutPlaintiffPerformance : Bool := false
  courtFoundMinorShortfall : Bool := false
  outstandingFixedByCourt : Option Nat := none

inductive JudicialResult (Duty : Type) where
  | outside328 | notYetDue | outsideBalance | ownPerformanceMissing | inconsistentFinding
  | deadlineCondition (reason : ConditionalPerformance.Issue)
  | limitedByDeclaration (measure : Measure) (unaffectedQty : Nat)
  | passes328 (claimed : Duty)
  | courtMayGrant (claimed : Duty) (plaintiffOwes : Nat)

/-- Только препятствие по ст. 328. Для отделимых единиц взыскиваемая
часть и уже полученное истцом сопоставляются с его встречным вкладом.
Другие условия судебной защиты устанавливаются отдельно. -/
def inKind (t : Terms) (journal : Journal) (plaintiff : Side) (qty day : Nat)
    (facts : CourtFacts := {}) : JudicialResult (Obligation Party Act) := Id.run do
  if t.relation ≠ .exchange then return .outside328
  let defendant := plaintiff.other
  if qty = 0 ∨ remaining s journal defendant day < qty then return .outsideBalance
  match (t.deadline defendant).period s journal defendant t.calendar day with
  | .error why => return .deadlineCondition why
  | .ok (.determined w) => if day < w.last then return .notYetDue
  | .ok _ => return .notYetDue
  let due := s.obligation defendant qty
  let collected := supplied s journal defendant day
  let provided := supplied s journal plaintiff day
  if t.courtWithoutOwnPerformance plaintiff ||
      s.value defendant (collected + qty) ≤ s.value plaintiff provided then return .passes328 due
  if facts.disputeAboutPlaintiffPerformance && facts.courtFoundMinorShortfall then
    if let some outstanding := facts.outstandingFixedByCourt then
      if outstanding ≤ s.total plaintiff then return .courtMayGrant due outstanding
      return .inconsistentFinding
  return .ownPerformanceMissing

structure Declaration where
  measure : Measure
  delivered : Delivery
  qty : Nat
  risk : Option Forecast := none

/-- Дело с одним заявлением ответчика. Сначала устанавливается его
правовой эффект, затем применяются общие предпосылки иска. Если требование
охватывает защищённую часть, отдельно виден остаток вне этого заявления. -/
def suit (t : Terms) (journal : Journal) (plaintiff : Side) (qty day : Nat)
    (defence : Option Declaration := none) (facts : CourtFacts := {}) :
    Except Issue (JudicialResult (Obligation Party Act)) := do
  if t.relation ≠ .exchange then return .outside328
  let left := remaining s journal plaintiff.other day
  if qty = 0 ∨ left < qty then return .outsideBalance
  if let some d := defence then
    let affected ← exercised s t journal plaintiff.other d.measure d.risk d.delivered d.qty day
    if left - affected < qty then return .limitedByDeclaration d.measure (left - affected)
  return inKind s t journal plaintiff qty day facts

inductive LossCause where
  | lawfulExerciseAlone
  | actionableBreach (provenCausalLoss : Nat)

def lossClaim (injured : Side) (cause : LossCause) : Option (Obligation Party Act) :=
  let debtor := s.party injured.other
  let creditor := s.party injured
  match cause with
  | .lawfulExerciseAlone => none
  | .actionableBreach amount => Money.paymentDuty debtor creditor s.pay amount

theorem fullCounterperformanceLeavesNoProtection (t : Terms) (journal : Journal) (actor : Side)
    (measure : Measure) (risk : Option Forecast) (day : Nat) (reciprocal : t.relation = .exchange)
    (full : remaining s journal actor.other day = 0) :
    protection s t journal actor measure risk day = .ok ⟨0, .unnecessary⟩ := by
  simp [protection, reciprocal, full, bind, Except.bind, pure, Except.pure]

end Obligations.ReciprocalPerformance
