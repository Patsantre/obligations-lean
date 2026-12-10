import Obligations.CurrencyClause
import Obligations.DesignatedPayment

/-! Сарбаш, гл. 2, § 12, с. 76–79. Плата за пользование деньгами.
Редакция ст. 317.1 определяется для конкретного отношения до расчёта.
Дни пользования и срок уплаты начисленной суммы установлены по условиям дела. -/

namespace Obligations.InterestForUse
open CurrencyClause PaymentAllocation DesignatedPayment

inductive Basis where
  | law | agreement

inductive Regime where
  | original (bothCommercialOrganizations excludedByLawOrAgreement : Bool)
  | revised (providesForInterest : Option Basis)

inductive Agreement where
  | ordinary | bankDeposit | businessOfBoth
  deriving DecidableEq

inductive Capitalization where
  | noClause
  /-- На начало периода установлен размер прежних процентов, к которым
  по условию о капитализации уже наступил срок присоединения. -/
  | stipulated (agreement : Agreement) (eligibleInterest : Nat)

inductive Issue where
  | rateMissing
  | periodReversed
  | insufficientAccruedInterest
  | roundingNeeded
  deriving DecidableEq

def Capitalization.base (c : Capitalization) (d : PaymentComponents.Debt) : Except Issue Nat :=
  match c with
  | .noClause | .stipulated .ordinary _ => .ok d.principal
  | .stipulated .bankDeposit amount | .stipulated .businessOfBoth amount =>
    if amount ≤ d.useInterest then .ok (d.principal + amount) else .error .insufficientAccruedInterest

inductive Year where
  | common | leap

/-- Годовая ставка в базисных пунктах, 100 б.п. = 1 % годовых.
specificBps — установленный законом или договором размер, если он есть.
Настоящий календарь использует фактическое число дней в году. -/
structure Day where
  year : Year
  refinancingBps : Option Nat
  keyBps : Option Nat
  specificBps : Option Nat := none

inductive Benchmark where
  | refinancing | keyRate

def Regime.benchmark : Regime → Option Benchmark
  | .original true false => some .refinancing
  | .revised (some _) => some .keyRate
  | _ => none

def Regime.rate (r : Regime) (d : Day) : Except Issue Nat :=
  match r.benchmark with
  | none => .ok 0
  | some benchmark =>
    let fallback := match benchmark with
      | .refinancing => d.refinancingBps
      | .keyRate => d.keyBps
    (d.specificBps.orElse (fun _ => fallback)).elim (.error Issue.rateMissing) Except.ok

def add (a b : Nominal) : Nominal :=
  .reduced (a.numerator * b.denominator + b.numerator * a.denominator)
    (a.denominator * b.denominator) (Nat.mul_pos a.positive b.positive)

def dailyAmountAtRate (base : Nat) (bps : Nominal) : Year → Nominal
  | .common => .reduced (base * bps.numerator) ((10000 * 365) * bps.denominator)
      (Nat.mul_pos (by decide) bps.positive)
  | .leap => .reduced (base * bps.numerator) ((10000 * 366) * bps.denominator)
      (Nat.mul_pos (by decide) bps.positive)

def dailyAmount (base bps : Nat) (year : Year) : Nominal :=
  dailyAmountAtRate base (.whole bps) year

def interestOnDay (base : Nat) (regime : Regime) (day : Day) : Except Issue Nominal := do
  if base = 0 then return 0
  return dailyAmount base (← regime.rate day) day.year

/-- Суммируем точные дневные доли со следующего дня по последний включительно.
Правовое основание и ставку задаёт вызывающий расчёт. -/
def accrueDays (fromExclusive throughDay : Nat) (amount : Nat → Except Issue Nominal) :
    Except Issue Nominal := do
  if throughDay < fromExclusive then throw .periodReversed
  (List.range (throughDay - fromExclusive)).foldlM (init := Nominal.whole 0) fun total offset => do
    return add total (← amount (fromExclusive + offset + 1))

/-- Учёт по выбранному договору. На throughDay прежние периоды закрыты.
Каждый следующий период оканчивается в день, когда его проценты становятся
причитающимися. Внутри периода основной долг и капитализированная часть постоянны. -/
structure Account (s : Sales IdType Party Item) where
  side : Side
  accounts : Accounts s
  throughDay : Nat

def Account.closePeriod {s : Sales IdType Party Item} (a : Account s) (endDay : Nat)
    (regime : Regime) (calendar : Nat → Day) (capitalization : Capitalization := .noClause)
    (rounding : Rounding := .exact) : Except Issue (Account s) := do
  if endDay < a.throughDay then throw .periodReversed
  if endDay = a.throughDay then return a
  if regime.benchmark.isNone then return { a with throughDay := endDay }
  let base ← capitalization.base (a.accounts.debt a.side)
  let accrued ← accrueDays a.throughDay endDay (fun day => interestOnDay base regime (calendar day))
  let .ok due := accrued.quote .one rounding | throw .roundingNeeded
  let charges := a.accounts.charges a.side
  let updated := { charges with useInterest := charges.useInterest + due }
  let accounts := match a.side with
    | .first => { a.accounts with first := updated }
    | .second => { a.accounts with second := updated }
  return { a with accounts, throughDay := endDay }

/-- Платёж в конце закрытого периода. Учитывается обычная очерёдность
этого договора. Излишек в копейках возвращается отдельно. -/
def Account.pay [DecidableEq IdType] {s : Sales IdType Party Item} (a : Account s) (kopecks : Nat) :
    Except Unresolved (Account s × Nat) := do
  let receipt ← a.accounts.payById (s.contract a.side).id a.throughDay kopecks
  return ({ a with accounts := receipt.after }, receipt.unapplied)

theorem alreadyClosed {s : Sales IdType Party Item} (a : Account s) (regime : Regime)
    (calendar : Nat → Day) (cap : Capitalization) (rounding : Rounding) :
    a.closePeriod a.throughDay regime calendar cap rounding = .ok a := by
  simp [Account.closePeriod, pure, Except.pure, bind, Except.bind]

theorem noInterestWithoutBasis {s : Sales IdType Party Item} (a : Account s) (endDay : Nat)
    (later : a.throughDay < endDay) (calendar : Nat → Day) (cap : Capitalization) (rounding : Rounding) :
    a.closePeriod endDay (.revised none) calendar cap rounding = .ok { a with throughDay := endDay } := by
  simp [Account.closePeriod, Regime.benchmark, Nat.not_lt_of_ge (Nat.le_of_lt later),
    Ne.symm (Nat.ne_of_lt later), pure, Except.pure, bind, Except.bind]

private def sales : Sales String String Nat :=
  ⟨"продавец", "покупатель", ⟨"А", 17, 36500, 20, .unsecured⟩,
    ⟨"Б", 18, 120, 20, .unsecured⟩, by decide⟩
private def opening : Account sales := ⟨.first, ⟨sales.opening, {}, {}⟩, 0⟩
private def calendar (day : Nat) : Day := ⟨.common, some 800, some (if day ≤ 10 then 1000 else 1200), none⟩
private def beforePayment (regime : Regime) := opening.closePeriod 10 regime calendar
private def firstDebt (a : Account sales) := a.accounts.debt .first

example :
    (beforePayment (.original true false)).map (fun a => (firstDebt a).useInterest) = .ok 8000 ∧
    (beforePayment (.original true true)).map (fun a => (firstDebt a).useInterest) = .ok 0 ∧
    (beforePayment (.original false false)).map (fun a => (firstDebt a).useInterest) = .ok 0 ∧
    (beforePayment (.revised none)).map (fun a => (firstDebt a).useInterest) = .ok 0 ∧
    (beforePayment (.revised (some .agreement))).map (fun a => (firstDebt a).useInterest) = .ok 10000 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

example :
    let onePeriod := opening.closePeriod 20 (.revised (some .law)) calendar
    onePeriod.map (fun a => (firstDebt a).useInterest) = .ok 22000 ∧
    (opening.closePeriod 1 (.revised (some .agreement))
      (fun _ => ⟨.leap, none, none, some 1⟩)).map firstDebt = .error .roundingNeeded := by
  exact ⟨rfl, rfl⟩

/-- 18 350 рублей погашают 100 рублей платы за пользование и 18 250
рублей цены. В следующие десять дней под 12 % набегает 60 рублей.
Вторая продажа и проценты за просрочку учитываются отдельно. -/
example :
    let regime := Regime.revised (some .agreement)
    let result := do
      let a ← (beforePayment regime).toOption
      let (b, excess) ← (a.pay 1835000).toOption
      let c ← (b.closePeriod 20 regime calendar).toOption
      return (firstDebt b, firstDebt c, c.accounts.debt .second, excess)
    result = some (⟨0, 0, 1825000, 0⟩, ⟨0, 6000, 1825000, 0⟩, ⟨0, 0, 12000, 0⟩, 0) := rfl

example :
    let d : PaymentComponents.Debt := ⟨50, 100, 36500, 80⟩
    Capitalization.noClause.base d = .ok 36500 ∧
    (Capitalization.stipulated .ordinary 100).base d = .ok 36500 ∧
    (Capitalization.stipulated .businessOfBoth 100).base d = .ok 36600 ∧
    (Capitalization.stipulated .bankDeposit 60).base d = .ok 36560 ∧
    (Capitalization.stipulated .businessOfBoth 101).base d = .error .insufficientAccruedInterest ∧
    interestOnDay 36600 (.revised (some .law)) ⟨.leap, none, none, some 100⟩ = .ok 1 ∧
    interestOnDay 36600 (.revised (some .law)) ⟨.leap, none, none, none⟩ = .error .rateMissing := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Obligations.InterestForUse
