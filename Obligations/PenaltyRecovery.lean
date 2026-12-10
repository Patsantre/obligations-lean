import Obligations.DamageSources

/-! Сарбаш, гл. 5, § 3, с. 263–265. Одно нарушение может затрагивать
два требования с разным предметом доказывания. -/
namespace Obligations.Damages.PenaltyRecovery
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party Act Action : Type}

inductive Kind where | offset | exclusive | cumulative | alternative deriving DecidableEq
inductive Remedy where | penalty | damages deriving DecidableEq

structure Election (Key Party : Type) (Action : Type := Remedy) where
  ref : Ref Key Party
  byParty : Party
  remedy : Action
  /-- Момент юридически действительного выбора по данному эпизоду. -/
  effective : Moment
  established : Evidence

inductive Basis (Key : Type) where | law (provision : Key) | agreement (clause : Key)

structure Terms (Key Party : Type) where
  ref : Ref Key Party
  basis : Basis Key
  kind : Kind
  /-- Установлено, что именно это положение изменяет соотношение требований
  для данного нарушения. -/
  applies : Evidence

structure Choices (Key Party : Type) (Action : Type := Remedy) where
  completeThrough : Moment
  history : List (Election Key Party Action) := []

private def firstEffective (xs : List (Election Key Party Action)) :=
  xs.foldl (fun first e => match first with
    | none => some e
    | some prev => if e.effective.before prev.effective then some e else first) none

theorem laterDeclarationKeepsFirst (xs : List (Election Key Party Action)) (first next : Election Key Party Action)
    (chosen : firstEffective xs = some first) (later : next.effective.before first.effective = false) :
    firstEffective (xs ++ [next]) = some first := by
  unfold firstEffective at chosen ⊢
  simp [List.foldl_append,chosen,later]

/-- Выбор фиксируется первым действительным волеизъявлением кредитора.
Если две несовместимые записи имеют одну отметку, требуется их порядок. -/
def Choices.atTime [DecidableEq Key] [DecidableEq Party] [DecidableEq Action] (c : Choices Key Party Action) (r : Ref Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Option Action) := do
  if asOf.before cut then throw .chronology
  if c.completeThrough.before cut then throw .incomplete
  let eligible := c.history.filter (fun e => e.ref == r && e.byParty == r.creditor &&
    !e.effective.before r.occurred && !cut.before e.effective)
  for e in eligible do
    if let .decided true known := e.established then
      if known.before e.effective && !asOf.before known then throw .chronology
  let confirmed := eligible.filter (fun e => e.established.atTime asOf == some true)
  let first := firstEffective confirmed
  let possible := eligible.filter (fun e => (e.established.atTime asOf).isNone)
  let some first := first | if possible.isEmpty then return none else throw .electionEvidence
  if confirmed.any (fun e => e.effective == first.effective && e.remedy != first.remedy) then throw .conflictingElections
  if possible.any (fun e => !first.effective.before e.effective && e.remedy != first.remedy) then throw .electionEvidence
  return some first.remedy

structure Review where
  /-- Период, к которому относятся выводы суда по ст. 404 и 333. -/
  throughDay : Nat
  known : Moment
  findings : Penalty.Findings
  contribution : Option Penalty.Contribution404 := none
  award333 : Option Nat := none
  legalFloor : Nat := 0

structure Accrual (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  incident : Penalty.Incident Key Party
  law : Option Penalty.Statutory := none
  clause : Option (Penalty.Clause Key) := none
  /-- Срез на конец последнего дня при исчислении дневной пени.
  Юридически учитываемые дни и базы задаёт история нарушения. -/
  throughDay : Nat
  rounding : CurrencyClause.Rounding := .exact
  review : Option Review := none
  /-- База денежной санкции с учётом препятствий на день оценки. -/
  adjustBase : Option (Nat → Moment → Nat → Except (Issue Key) Nat) := none

def Accrual.selected [DecidableEq Key] [DecidableEq Party] (a : Accrual Key Party)
    (f : File Key Party) : Except (Issue Key) (Option Penalty.Selected) := do
  let i := a.incident
  let r := a.ref
  if r != f.ref || a.currency != f.market.currency || i.debtId != r.duty || i.debtor != r.debtor ||
      i.creditor != r.creditor then throw .scope
  if a.throughDay < r.occurred.day then return none
  if (i.breachOn r.occurred.day).isNone then throw .scope
  (Penalty.select i.debtId i.basis a.law a.clause).mapError (fun _ => Issue.penaltyEvidence)

private def Accrual.amount [DecidableEq Key] [DecidableEq Party] (a : Accrual Key Party)
    (file : File Key Party) (tariff : Penalty.Selected) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  let last := min a.throughDay cut.day
  let period : Penalty.Period := ⟨a.ref.occurred.day,some last⟩
  let incident ← match a.adjustBase with
    | none => pure a.incident
    | some adjust => a.incident.adjustMoneyBase period.firstDay last fun day opening status =>
      if status == .excused then pure 0 else adjust day asOf opening
  let n ← ((incident.assess tariff period last).amount a.rounding).mapError (fun _ => Issue.penaltyEvidence)
  let mut active := a.review
  if let some review := active then
    if review.known.day < review.throughDay then throw .chronology
    if last < review.throughDay && (asOf.before review.known || (review.award333.isNone && review.contribution.isNone)) then
      active := none
    else if last != review.throughDay || asOf.before review.known then throw .penaltyEvidence
  let mut contribution := active.bind (·.contribution)
  if let some r ← CreditorConduct.select file.creditorConduct a.ref .penalty cut then
    if r.throughTime.day != last then throw .penaltyEvidence
    if contribution.any (fun c => !c.established || c.remainingByCourt > n) then throw .penaltyEvidence
    let prior := contribution.elim n (·.remainingByCourt)
    let extra ← r.deduction a.ref a.currency cut asOf prior (n-prior)
    contribution := some ⟨true,prior-extra⟩
  let some review := active | return contribution.elim n (·.remainingByCourt)
  let d ← (Penalty.decideAmount ⟨tariff.origin,n⟩ contribution review.findings review.award333 review.legalFloor).mapError
    (fun _ => Issue.penaltyEvidence)
  return d.awarded

/-- Обе суммы можно требовать в пределах их остатков. До альтернативного
выбора каждое значение показывает последствия соответствующего варианта. -/
inductive Rights (α : Type) where
  | payable (penalty damages : α)
  | alternatives (ifPenalty ifDamages : α)
  deriving DecidableEq

def Rights.map (f : α → β) : Rights α → Rights β
  | .payable p d => .payable (f p) (f d)
  | .alternatives p d => .alternatives (f p) (f d)

abbrev Balances (Key : Type) := Rights (Except (Issue Key) Nat)

def duties (r : Ref Key Party) (currency : Key) (pay : Key → Nat → Act) (b : Balances Key) :=
  b.map (fun amount => amount.map (Money.paymentDuty r.debtor r.creditor (pay currency)))

private def grossDamages [DecidableEq Key] [DecidableEq Party] (f : File Key Party)
    (eligible : Except (Issue Key) Bool) (rule : Penalty.DamagesRule) (amount : Except (Issue Key) Nat)
    (cut asOf : Moment) (otherCover : Except (Issue Key) Nat) (upTo : Option Nat := none) :
    Except (Issue Key) Nat := do
  if rule == .exclusive || rule == .choosePenalty then return 0
  if !(← eligible) || (f.boundedDamages 1 cut asOf).toOption == some 0 then return 0
  let receipts ← f.entries cut asOf (fun c => c matches .restored _)
  let gross := (← f.assessLoss receipts cut asOf).net
  let loss ← if gross == 0 then pure 0 else otherCover.map (gross - ·)
  let n ← if rule == .offset && loss > 0 then amount else pure 0
  let uncovered := (rule.split n loss).damages
  -- Для распределения платежа достаточно установить покрытие в пределах его суммы.
  f.boundedDamages (upTo.elim uncovered (min uncovered)) cut asOf

/-- Доказательства размера второго требования нужны только при зачтённом
платеже по нему, который способен уменьшить первое требование. -/
private def balance [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (rule : Penalty.DamagesRule)
    (own other : Credit Key) (amount : Except (Issue Key) Nat)
    (otherUpTo : Nat → Except (Issue Key) Nat) (cut asOf : Moment) :
    Except (Issue Key) Nat := do
  let due ← amount
  if due == 0 then return 0
  let paid := sumCredits (← f.entries cut asOf (· == own)) own
  if due ≤ paid || rule != .offset then return due - paid
  let otherPaid := sumCredits (← f.entries cut asOf (· == other)) other
  if otherPaid == 0 then return due - paid
  return rule.remaining due paid (← otherUpTo otherPaid) otherPaid

structure Amounts (Key : Type) where
  interest : Except (Issue Key) Nat
  penalty : Except (Issue Key) Nat
  damages : Except (Issue Key) Nat

/-- Сначала платежи удовлетворяют указанное в них требование. Избыток по
ст. 395 и зачётным требованиям уменьшает общий остаток только один раз.
При нескольких остатках сначала погашаются убытки, затем зачётная пеня. -/
def settleAmounts [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (eligible : Except (Issue Key) Bool)
    (rule : Penalty.DamagesRule) (penalty interest : Except (Issue Key) Nat) (cut asOf : Moment)
    (withInterest : Bool) : Amounts Key := Id.run do
  let loss := fun cap => grossDamages f eligible rule penalty cut asOf interest cap
  let fine := if rule == .chooseLoss then .ok 0 else
    balance f rule .paidPenalty .paidDamages penalty (fun paid => loss (some paid)) cut asOf
  let damages := balance f rule .paidDamages .paidPenalty (loss none) (fun _ => penalty) cut asOf
  if !withInterest then return ⟨.ok 0,fine,damages⟩
  let paid := fun credit => (f.entries cut asOf (· == credit)).map (sumCredits · credit)
  let interestLeft := do
    let due ← interest
    if due == 0 then return 0
    let remaining := due - (← paid .paidInterest395)
    if remaining == 0 then return 0
    let paidPenalty ← if rule == .offset then paid .paidPenalty else pure 0
    let credited := (← paid .paidDamages) + paidPenalty
    if credited == 0 then return remaining
    if rule == .offset && penalty.toOption.any (credited ≤ ·) then return remaining
    let uncovered ← loss (some credited)
    if credited ≤ uncovered then return remaining
    let sanction ← if rule == .offset then penalty else pure 0
    return remaining - (credited - uncovered - sanction)
  -- Верхняя граница нужна только для исключения заведомо нулевого избытка.
  -- Любая сумма, фактически зачтённая в другой остаток, проверяется через entries.
  let interestExcess := do
    let rows := f.receipts.filter (fun r => r.ref == f.ref && !cut.before r.when)
    let upper := sumCredits rows .paidInterest395
    if upper == 0 then return 0
    let due ← interest
    if upper ≤ due then return 0
    return (← paid .paidInterest395) - due
  let applyExcess := fun (due prior : Except (Issue Key) Nat) => do
    let n ← due
    if n == 0 then return 0
    let excess ← interestExcess
    if excess == 0 then return n
    return n - (excess - (← prior))
  return ⟨interestLeft, if rule == .offset then applyExcess fine damages else fine,
    applyExcess damages (.ok 0)⟩

private structure Report (Key : Type) where
  /-- До выбора альтернативной меры суммы относятся к двум разным вариантам. -/
  rule : Option Penalty.DamagesRule
  sums : Amounts Key

private def report [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (kind : Kind)
    (choices : Choices Key Party) (amount : Except (Issue Key) Nat) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (damageEligible : Except (Issue Key) Bool) (withInterest : Bool) :
    Except (Issue Key) (Report Key) := do
  let sums := fun rule => settleAmounts f damageEligible rule amount otherCover cut asOf withInterest
  let payable := fun rule => Report.mk (some rule) (sums rule)
  match kind with
  | .offset => return payable .offset
  | .cumulative => return payable .cumulative
  | .exclusive => return payable .exclusive
  | .alternative =>
    let chosen ← choices.atTime f.ref cut asOf
    -- Зачтённое погашение альтернативной меры должно согласовываться
    -- с доказанным выбором. Одностороннего назначения платежа для выбора мало.
    let checkPaid := fun (branch : Remedy) => do
      let credit : Credit Key := if branch == .penalty then .paidPenalty else .paidDamages
      let receipts ← f.entries cut asOf (· == credit)
      if sumCredits receipts credit > 0 then throw (Issue.incompatibleCredit (Key := Key))
    match chosen with
    | some .penalty => checkPaid .damages; return payable .choosePenalty
    | some .damages => checkPaid .penalty; return payable .chooseLoss
    | none =>
      checkPaid .damages
      checkPaid .penalty
      let loss := sums .chooseLoss
      return ⟨none,⟨loss.interest,(sums .choosePenalty).penalty,loss.damages⟩⟩

/-- Для подтверждённого нарушения санкция выводится из условия или закона.
Отсутствие действительной неустойки оставляет обычное требование об убытках. -/
private def assessReport [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (withInterest := true) :
    Except (Issue Key) (Report Key) := do
  if !(← f.actionable b cut asOf (forPeriodPenalty := true)) then return ⟨some .chooseLoss,⟨.ok 0,.ok 0,.ok 0⟩⟩
  let damageEligible := f.actionable b cut asOf
  let selected ← a.selected f
  let some tariff := selected | do
    if f.penalty.isSome then throw .scope
    let s := settleAmounts f damageEligible .chooseLoss (.ok 0) otherCover cut asOf withInterest
    return ⟨some .chooseLoss,s⟩
  let mut kind := Kind.offset
  if let some term := terms then
    if term.ref != f.ref then throw .scope
    let some applies := term.applies.atTime asOf | throw .penaltyEvidence
    if applies then kind := term.kind
  let amount := a.amount f tariff cut asOf
  if let some prev := f.penalty then
    -- При наличии уже установленной санкции новая оценка должна описывать
    -- тот же период и основание. Расхождение требует согласования сведений.
    if prev.ref != f.ref || prev.currency != a.currency || prev.accruedThrough.day != min a.throughDay cut.day ||
       cut.before prev.accruedThrough || asOf.before prev.known || prev.known.before prev.accruedThrough then throw .penaltyEvidence
    if (← amount) != prev.decision.awarded then throw .penaltyEvidence
    let priorKind := match prev.rule with
      | .offset => Kind.offset | .exclusive => .exclusive | .cumulative => .cumulative | _ => .alternative
    if priorKind != kind then throw .scope
    if kind == .alternative then
      let choice ← choices.atTime f.ref cut asOf
      if choice != some (if prev.rule == .choosePenalty then .penalty else .damages) then throw .electionEvidence
  report f kind choices amount cut asOf otherCover damageEligible withInterest

def assessWithInterest [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat) (withInterest := true) :
    Except (Issue Key) (Except (Issue Key) Nat × Balances Key) := do
  let r ← assessReport f b a terms choices cut asOf otherCover withInterest
  let rights := if r.rule.isSome then Rights.payable else Rights.alternatives
  return (r.sums.interest,rights r.sums.penalty r.sums.damages)

def Accrual.usesFiledTerms (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) :=
  a.law.isNone && a.clause.isNone && a.review.isNone && a.adjustBase.isNone && terms.isNone && choices.history.isEmpty

/-- Денежные обязанности по уже выбранной мере и фактически оценённые потери.
При исключительной неустойке оценка размера убытков не требуется. -/
def award [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Breach Key Party)
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party)
    (cut asOf : Moment) (pay : Key → Nat → Act) : Except (Issue Key) (Award Party Act) := do
  -- В прежних делах санкция могла быть задана только готовым судебным расчётом.
  if a.usesFiledTerms terms choices then
    return ← f.award (some b) cut asOf pay
  let r ← assessReport f (some b) a terms choices cut asOf (.ok 0) false
  let some rule := r.rule | throw .electionEvidence
  let penalty ← r.sums.penalty
  let damages ← r.sums.damages
  let duty := Money.paymentDuty f.ref.debtor f.ref.creditor (pay f.market.currency)
  let base : Award Party Act := {penalty,damages,penaltyDuty := duty penalty,damagesDuty := duty damages}
  if rule == .exclusive || rule == .choosePenalty then return base
  if !(← f.actionable (some b) cut asOf) || (f.boundedDamages 1 cut asOf).toOption == some 0 then return base
  let receipts ← f.entries cut asOf (fun c => c matches .restored _)
  let loss ← f.assessLoss receipts cut asOf
  return {base with actual := loss.actual,profit := loss.profit,restored := loss.restored,
                    furtherReduction404 := loss.furtherReduction404}

def assess [DecidableEq Key] [DecidableEq Party] (f : File Key Party) (b : Option (Breach Key Party))
    (a : Accrual Key Party) (terms : Option (Terms Key Party)) (choices : Choices Key Party) (cut asOf : Moment)
    (otherCover : Except (Issue Key) Nat := .ok 0) : Except (Issue Key) (Balances Key) :=
  (assessWithInterest f b a terms choices cut asOf otherCover false).map Prod.snd

end Obligations.Damages.PenaltyRecovery
