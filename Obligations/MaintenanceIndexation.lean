import Obligations.CurrencyClause

/-! Сарбаш, гл. 2, § 13, с. 79–80. Статьи 318 и 1091 ГК РФ,
пп. 34–36 постановления Пленума ВС РФ № 54. Все суммы в копейках. -/

namespace Obligations.MaintenanceIndexation
open CurrencyClause

inductive Purpose where
  | injuryToLifeOrHealth | lifetimeMaintenance | otherDirectSupport | otherPayment
  deriving DecidableEq

abbrev Positive := { n : Nat // 0 < n }

inductive RegionalMinimum where
  | set (perCapita : Positive)
  | notEstablished
  | unknown

/-- Прожиточный минимум на душу населения по месту жительства получателя
и федеральная величина за тот же период. -/
structure Minimum where
  regional : RegionalMinimum
  federal : Option Positive := none

inductive Issue where
  | outsideArticle318 | regionalStatusUnknown | federalMinimumMissing | roundingNeeded
  deriving DecidableEq, Repr

def Minimum.level (m : Minimum) : Except Issue Positive :=
  match m.regional with
  | .set x => .ok x
  | .notEstablished => m.federal.elim (.error .federalMinimumMissing) Except.ok
  | .unknown => .error .regionalStatusUnknown

inductive Method where
  /-- Сопоставимые значения на исходную дату и для данной выплаты.
  Уже достигнутый законный размер сохраняется при снижении показателя. -/
  | subsistence (initial current : Minimum) (protectedAmount : Nat)
  /-- Другой порядок прямо установлен законом. Коэффициент применяется
  к указанной для него исходной сумме. -/
  | specialStatute (factor : Rate)

/-- Сначала сопоставляем точное значение с денежным минимумом. Благодаря
этому более высокая гарантия действует и тогда, когда отношение даёт
дробную копейку. Округление относится к конечной сумме выплаты. -/
private def atLeast (n : Nominal) (floor : Nat) : Nominal :=
  if n.numerator < floor * n.denominator then .whole floor else n

def Method.guarantee (method : Method) (purpose : Purpose) (base : Nat) : Except Issue Nominal := do
  if purpose = .otherPayment then throw .outsideArticle318
  match method with
  | .specialStatute r =>
    return .reduced (base * r.paymentUnits) r.debtUnits r.positiveDebt
  | .subsistence initial current priorAmount =>
    let old ← initial.level
    let now ← current.level
    let indexed := Nominal.reduced (base * now.val) old.val old.property
    let floor := max base priorAmount
    match purpose, current.regional with
    | .injuryToLifeOrHealth, .notEstablished => return atLeast indexed (max floor now.val)
    | _, _ => return atLeast indexed floor

/-- amountByTerms — сумма за тот же период, рассчитанная по условиям
обязательства. Пункт 34 Пленума допускает повышение законной гарантии. -/
def installmentAmount (purpose : Purpose) (base : Nat) (method : Method)
    (amountByTerms : Option Nat := none) (rounding : Rounding := .exact) : Except Issue Nat := do
  let minimum ← method.guarantee purpose base
  let amount := atLeast minimum (amountByTerms.getD 0)
  let .ok kopecks := amount.quote .one rounding | throw .roundingNeeded
  return kopecks

/-- Последующие сопоставимые периоды одного ряда. На каждом шаге
исходная база сохраняется, а уже достигнутый законный размер переходит
в следующий период. Договорную надбавку за отдельный период сюда не включаем. -/
def subsistenceSchedule (purpose : Purpose) (base : Nat) (initial : Minimum)
    (periods : List Minimum) (previousGuarantee : Nat := 0) (rounding : Rounding := .exact) :
    Except Issue (List Nat) := do
  let (_, payments) ← periods.foldlM (init := (previousGuarantee, [])) fun (previous, amounts) level => do
    let next ← installmentAmount purpose base (.subsistence initial level previous) none rounding
    return (next, next :: amounts)
  return payments.reverse

theorem termsCannotLowerGuarantee (n : Nominal) (amount : Nat) :
    n.numerator * (atLeast n amount).denominator ≤ (atLeast n amount).numerator * n.denominator := by
  unfold atLeast
  split
  · simp [Nominal.whole]; omega
  · exact Nat.le_refl _

theorem honoredHigherAmount (n : Nominal) (amount : Nat) (higher : n.numerator < amount * n.denominator) :
    atLeast n amount = .whole amount := by simp [atLeast, higher]

theorem weakerTermPreservesInstallment (purpose : Purpose) (base term : Nat) (method : Method)
    (n : Nominal) (known : method.guarantee purpose base = .ok n)
    (noHigher : term * n.denominator ≤ n.numerator) (rounding : Rounding) :
    installmentAmount purpose base method (some term) rounding =
      installmentAmount purpose base method none rounding := by
  simp [installmentAmount, known, atLeast, Nat.not_lt_of_ge noHigher, Nat.not_lt_zero, bind, Except.bind]

end Obligations.MaintenanceIndexation
