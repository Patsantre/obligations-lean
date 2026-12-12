import Obligations.Penalty

/-! Сарбаш, гл. 3, § 5, с. 130–135. Статьи 333, 394 и 404 ГК РФ.
Размер снижения вводится из судебной оценки обстоятельств конкретного дела. -/
namespace Obligations.Penalty

inductive Debtor where
  | business | other
  deriving DecidableEq

inductive Motion where
  | none | reasonedFirstInstance | reasonedAppealAsFirst | firstRaisedOnOrdinaryAppeal
  deriving DecidableEq

def Motion.timely : Motion → Bool
  | .reasonedFirstInstance | .reasonedAppealAsFirst => true
  | _ => false

inductive PaymentHistory where
  | unpaid | collectedByCreditor | transferredVoluntarily | involuntaryTransferProved
  deriving DecidableEq

structure Findings where
  debtor : Debtor
  motion : Motion := .none
  courtRaisedAndDiscussed : Bool := false
  clearlyDisproportionate : Bool := false
  exceptionalCase : Bool := false
  unjustifiedBenefitProved : Bool := false
  history : PaymentHistory := .unpaid
  /-- Для законной неустойки с договорным повышением необходима отдельная
  квалификация спорной части, если от этого зависит исход проверки. -/
  increasedPartTreatedAsContractual : Option Bool := none

inductive Review where
  | noGround | mayReduce | classifyIncrease
  deriving DecidableEq

def Findings.review (f : Findings) (origin : Origin) : Review :=
  if f.history = .transferredVoluntarily || !f.clearlyDisproportionate then .noGround
  else if !f.motion.timely && !(f.debtor = .other && f.courtRaisedAndDiscussed) then .noGround
  else if f.debtor = .other || origin = .statute || (f.exceptionalCase && f.unjustifiedBenefitProved)
    then .mayReduce
  else match origin with
    | .increasedStatute => match f.increasedPartTreatedAsContractual with
      | none => .classifyIncrease | some true => .noGround | some false => .mayReduce
    | _ => .noGround

inductive ReviewIssue where
  | ground404NotEstablished | amountExceedsAccrual | classifyIncreasedPenalty
  | decisionRequired | unsupportedReduction | invalidAward | minimumUnitUnresolved
  deriving DecidableEq

structure Contribution404 where
  /-- Установлены основания ст. 404 и оставшаяся сумма ответственности.
  Ранее исключённые дни просрочки повторно в это уменьшение не включаются. -/
  established : Bool
  remainingByCourt : Nat

structure Decision where
  accrued : Nat
  after404 : Nat
  awarded : Nat
  deriving DecidableEq

def Decision.orderedAmounts (d : Decision) : Bool :=
  decide (d.awarded ≤ d.after404 ∧ d.after404 ≤ d.accrued)

/-- Сарбаш не рассматривает невозможность строгого уменьшения одной копейки
при положительном присуждении. Сохранение минимальной суммы — реконструкция. -/
inductive MinimumUnitReading where
  | bookGap | keepMinimum
  deriving DecidableEq

def decideAmount (a : Accrued) (contribution : Option Contribution404) (f : Findings)
    (award333 : Option Nat) (applicableLegalFloor := 0)
    (minimumUnit := MinimumUnitReading.bookGap) : Except ReviewIssue Decision := do
  let adjusted ← match contribution with
    | none => pure a.amount
    | some c =>
      if !c.established then throw .ground404NotEstablished
      else if a.amount < c.remainingByCourt then throw .amountExceedsAccrual
      else pure c.remainingByCourt
  if adjusted = 0 then
    if award333.any (· != 0) then throw .invalidAward
    return ⟨a.amount, 0, 0⟩
  match f.review a.origin with
  | .classifyIncrease => throw .classifyIncreasedPenalty
  | .noGround =>
    if award333.any (· != adjusted) then throw .unsupportedReduction
    return ⟨a.amount, adjusted, adjusted⟩
  | .mayReduce =>
    if adjusted = 1 ∧ applicableLegalFloor = 0 then
      if award333.any (· != 1) then throw .invalidAward
      match minimumUnit with
      | .bookGap => throw .minimumUnitUnresolved
      | .keepMinimum =>
        if award333.isNone then throw .decisionRequired
        return ⟨a.amount, adjusted, 1⟩
    let some awarded := award333 | throw .decisionRequired
    if awarded = 0 ∨ adjusted < awarded ∨ awarded < min adjusted applicableLegalFloor
      then throw .invalidAward
    if awarded = adjusted && applicableLegalFloor < adjusted then throw .invalidAward
    return ⟨a.amount, adjusted, awarded⟩

theorem minimumUnit_classification (origin : Origin) (f : Findings) (grounds : f.review origin = .mayReduce) :
    (¬ ∃ n : Nat, 0 < n ∧ n < 1) ∧
    decideAmount ⟨origin, 1⟩ none f (some 1) = .error .minimumUnitUnresolved ∧
    decideAmount ⟨origin, 1⟩ none f (some 1) 0 .keepMinimum = .ok ⟨1, 1, 1⟩ := by
  refine ⟨by omega, ?_, ?_⟩ <;>
    simp [decideAmount, grounds, Bind.bind, Except.bind, pure, Except.pure] <;> rfl

inductive DamagesRule where
  | offset | exclusive | cumulative | choosePenalty | chooseLoss
  deriving DecidableEq

structure Compensation where
  penalty : Nat
  damages : Nat
  deriving DecidableEq

/-- Один и тот же эпизод. По зачётной неустойке учитываем присуждённую
сумму в соответствии с разбором Сарбаша на с. 135. Убытки здесь уже доказаны. -/
@[simp] def DamagesRule.split (rule : DamagesRule) (sanction provedLoss : Nat) : Compensation :=
  match rule with
  | .offset => ⟨sanction, provedLoss - sanction⟩
  | .exclusive | .choosePenalty => ⟨sanction, 0⟩
  | .cumulative => ⟨sanction, provedLoss⟩
  | .chooseLoss => ⟨0, provedLoss⟩

/-- Платёж погашает указанное требование. При зачётной неустойке часть
платежа сверх этого требования погашает общий остаток по тому же эпизоду.
Суммы требований уже учитывают судебное снижение и предел убытков. -/
def DamagesRule.remaining (rule : DamagesRule) (due paid otherDue otherPaid : Nat) : Nat :=
  if rule == .offset then due - paid - (otherPaid - otherDue) else due - paid

theorem offsetRemainingTotal (p d paidP paidD : Nat) :
    DamagesRule.offset.remaining p paidP d paidD + DamagesRule.offset.remaining d paidD p paidP =
      p + d - (paidP + paidD) := by
  simp only [DamagesRule.remaining, beq_self_eq_true, if_true]
  omega

abbrev Decision.compensation (d : Decision) (rule : DamagesRule) (provedLoss : Nat) : Compensation :=
  rule.split d.awarded provedLoss

theorem offsetPaysGreater (d : Decision) (loss : Nat) :
    let c := d.compensation .offset loss
    c.penalty + c.damages = max d.awarded loss := by
  simp only [Decision.compensation,DamagesRule.split]
  omega

def Compensation.claim {Id Party Act : Type} (c : Compensation) (incident : Incident Id Party)
    (pay : Nat → Act) (alreadySatisfied : Nat) :=
  Money.paymentDuty incident.debtor incident.creditor pay (c.penalty + c.damages - alreadySatisfied)

end Obligations.Penalty
