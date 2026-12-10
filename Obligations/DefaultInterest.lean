import Obligations.PenaltyRecovery

/-! Сарбаш, гл. 5, § 4, пп. 1–3, с. 266–270. Простые проценты на сумму
просроченного денежного долга и убытки от той же просрочки. -/
namespace Obligations.Damages.DefaultInterest
open CurrencyClause (Nominal Rounding)
open Surety (Moment)
variable {Key Party Act : Type}

inductive Ground where | latePayment | wrongfulRetention | evasionOfRefund | unjustReceipt
  deriving DecidableEq

inductive Issue (Key : Type) where
  | damages (why : Damages.Issue Key) | scope | chronology | incomplete
  | rate (day : Nat) | dayCount (day : Nat) | responsibility (day : Nat) | rounding | penaltyTerms
  | compoundEvidence | reviewEvidence | reviewPeriod | invalidReduction | belowFloor (minimum : Nat)
  deriving DecidableEq

inductive Specific (Key : Type) where | statute (id : Key) | agreement (id : Key)

structure Rates (Key : Type) where
  /-- Номера дней 01.06.2015 и 01.08.2016 в календаре дела. -/
  depositsFrom : Nat
  keyFrom : Nat
  ruble : Key
  year : Nat → InterestForUse.Year
  /-- Опубликованная для федерального округа и валюты ставка, в б.п. -/
  deposits : Key → Key → Nat → Option Nominal
  keyRate : Nat → Option Nominal
  /-- Ставка, самостоятельно установленная для иной валюты или более
  ранней редакции с учётом применимых правил именно данного дела. -/
  otherApplicable : Key → Key → Nat → Option Nominal := fun _ _ _ => none
  /-- Если применим иной делитель, он устанавливается отдельно. Для периода
  до 01.06.2015 требуется явная квалификация и ставки, и делителя. -/
  divisor : Nat → Option Nat := fun _ => none

def Rates.ordinary [DecidableEq Key] (r : Rates Key) (district currency : Key) (day : Nat) : Except (Issue Key) Nominal := do
  if r.keyFrom ≤ r.depositsFrom then throw .chronology
  let rate := if day < r.depositsFrom then r.otherApplicable district currency day
    else if day < r.keyFrom then r.deposits district currency day
    else if currency == r.ruble then r.keyRate day else r.otherApplicable district currency day
  rate.elim (.error (.rate day)) pure

structure Account (Key Party : Type) where
  ref : Ref Key Party
  ground : Ground
  currency : Key
  /-- Округ, определённый по надлежащей привязке для данного права. -/
  district : Key
  /-- Юридически просроченная денежная сумма на начало каждого дня. -/
  incident : Penalty.Incident Key Party
  completeThrough : Moment
  rates : Rates Key
  special : Option (Specific Key × (Nat → Option Nominal)) := none
  shorterThrough : Option Nat := none
  rounding : Rounding := .exact
  /-- Корректировка базы по ст. 405–406 на конкретный день и дату оценки.
  При interest = true проверяется база процентов, иначе — самой просрочки.
  Исходный остаток графика сохраняется и после перерыва в начислении. -/
  baseDuringDelay : Option (Bool → Nat → Moment → Nat → Except (Issue Key) Nat) := none

def Account.eligibleBase (a : Account Key Party) (interest : Bool) (day : Nat) (asOf : Moment)
    (base : Nat) : Except (Issue Key) Nat := do
  let some adjust := a.baseDuringDelay | return base
  if base == 0 then return 0
  let due ← adjust interest day asOf base
  if due > base then throw .scope
  return due

structure Accrued where
  firstCharged : Option Nat := none
  lastCharged : Option Nat := none
  exact : Nominal := 0
  amount : Nat := 0
  deriving DecidableEq

def Rates.daily (r : Rates Key) (day base : Nat) (rate : Nominal) : Except (Issue Key) Nominal := do
  if let some days := r.divisor day then
    if h : 0 < days then
      return .reduced (base*rate.numerator) ((10000*days)*rate.denominator)
        (Nat.mul_pos (Nat.mul_pos (by decide) h) rate.positive)
    throw (.dayCount day)
  if day < r.depositsFrom then throw (.dayCount day)
  return InterestForUse.dailyAmountAtRate base rate (r.year day)

def Account.hasDelay [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (cut asOf : Moment) :
    Except (Issue Key) Bool := do
  if asOf.before cut then throw .chronology
  if cut.before a.ref.occurred then return false
  if a.completeThrough.before cut then throw .incomplete
  let i := a.incident
  let r := a.ref
  if i.debtId != r.duty || i.creditor != r.creditor || i.debtor != r.debtor then throw .scope
  if r.occurred.day > 0 && (i.breachOn (r.occurred.day-1)).getD 0 > 0 then throw .scope
  return (i.breachOn r.occurred.day).getD 0 > 0

def Account.charge [DecidableEq Key] (a : Account Key Party) (day base : Nat) (ordinaryOnly : Bool) :
    Except (Issue Key) Nominal := do
  let rate ← match a.special with
    | some (_,lookup) => if ordinaryOnly then a.rates.ordinary a.district a.currency day
                         else (lookup day).elim (.error (.rate day)) pure
    | none => a.rates.ordinary a.district a.currency day
  a.rates.daily day base rate

def Accrued.addDay (out : Accrued) (day : Nat) (charge : Nominal) : Accrued :=
  ⟨out.firstCharged.orElse (fun _ => some day),some day,InterestForUse.add out.exact charge,0⟩

def Accrued.close (out : Accrued) (rounding : Rounding) : Except (Issue Key) Accrued := do
  let amount ← (out.exact.quote .one rounding).mapError (fun _ => Issue.rounding)
  return {out with amount}

/-- Один эпизод. На день платежа база берётся до его зачисления. После
полного погашения отдельная последующая просрочка образует новый эпизод. -/
def Account.accrued [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (cut asOf : Moment)
    (ordinaryOnly := false) : Except (Issue Key) Accrued := do
  if !(← a.hasDelay cut asOf) then return {}
  let r := a.ref
  let i := a.incident
  let mut out : Accrued := {}
  let last := min cut.day (a.shorterThrough.getD cut.day)
  for day in [r.occurred.day:last+1] do
    let opening := (i.breachOn day).getD 0
    if opening == 0 then break
    if i.responsibleOn day == .excused then continue
    let base ← a.eligibleBase true day asOf opening
    if base == 0 then continue
    match i.responsibleOn day with
    | .excused => continue
    | .unknown => throw (.responsibility day)
    | .liable => pure ()
    out := out.addDay day (← a.charge day base ordinaryOnly)
  out.close a.rounding

/-- Одна валюта, исходный график и зачисленные платежи по основному долгу.
Операции уплаты процентов передаются отдельно через тот же реестр убытков. -/
def ofInstallments (contract episode currency district : Key) (debt : Security.Installments Key Party)
    (firstLate : Nat) (complete : Moment) (rates : Rates Key) (responsibility : Nat → Penalty.Liability) :
    Account Key Party :=
  {ref := ⟨contract,debt.id,episode,debt.debtor,debt.creditor,⟨firstLate,0⟩⟩,ground := .latePayment,
   currency,district,incident := Penalty.installmentDelay debt responsibility,completeThrough := complete,rates}

/-- Начала непрерывных периодов просрочки по одному графику в пределах
предоставленной выписки. Остаток определяется по зачислениям в основной долг. -/
def installmentStarts (debt : Security.Installments Key Party) (throughDay : Nat) : List Nat := Id.run do
  let mut starts := #[]
  let mut wasOverdue := false
  for day in [debt.openedOn+1:throughDay+1] do
    let overdue := (debt.position (day-1)).due > 0
    if overdue && !wasOverdue then starts := starts.push day
    wasOverdue := overdue
  return starts.toList

structure Claims (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  accrued : Accrued
  interest : Except (Issue Key) Nat
  damages : Except (Issue Key) Nat

def uncoveredLoss (interest loss : Nat) : Nat :=
  (Penalty.DamagesRule.offset.split interest loss).damages

/-- При доказанных убытках, до зачёта платежей и без ограничения ответственности. -/
theorem interestAndUncoveredLoss (interest loss : Nat) :
    interest + uncoveredLoss interest loss = max interest loss := by
  simp only [uncoveredLoss, Penalty.DamagesRule.split]
  omega

/-- Сокращение периода начисления процентов само по себе не устраняет
оснований для возмещения доказанных потерь за остальные дни просрочки.
При смешанных причинах статья ущерба должна охватывать относимую часть. -/
def Account.responsible (a : Account Key Party) (throughDay : Nat) (asOf : Moment := ⟨throughDay,24⟩) : Except (Issue Key) Bool := do
  let mut unknown := none
  for day in [a.ref.occurred.day:throughDay+1] do
    let opening := (a.incident.breachOn day).getD 0
    if opening == 0 then break
    if a.incident.responsibleOn day == .excused then continue
    match a.eligibleBase false day asOf opening with
    | .ok 0 => continue
    | .error (.responsibility d) => unknown := some d; continue
    | .error err => throw err
    | .ok _ => pure ()
    match a.incident.responsibleOn day with
    | .liable => return true
    | .unknown => unknown := some day
    | .excused => pure ()
  if let some day := unknown then throw (.responsibility day)
  return false

/-- В этой выписке применяются простые проценты на основной долг. Оценка
обеих сумм отдельна: неполнота доказательств убытков не меняет проценты. -/
def Account.claims [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (cut asOf : Moment) : Except (Issue Key) (Claims Key Party) := do
  if f.ref != a.ref || a.currency != f.market.currency then throw .scope
  if asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw .incomplete
  let accrued ← a.accrued cut asOf
  if cut.before a.ref.occurred || (a.incident.breachOn a.ref.occurred.day).getD 0 == 0 then
    return ⟨a.ref,a.currency,accrued,.ok 0,.ok 0⟩
  if f.penalty.isSome then throw .penaltyTerms
  let interest := do
    let rows ← (f.entries cut asOf (· == .paidInterest395)).mapError Issue.damages
    return accrued.amount - sumCredits rows .paidInterest395
  let damages := do
    if !(← a.responsible cut.day asOf) then return 0
    let rows ← (f.entries cut asOf (fun c => c == .paidDamages || (c matches .restored _))).mapError Issue.damages
    let loss ← (f.assessLoss rows cut asOf).mapError Issue.damages
    let due ← (f.boundedDamages (uncoveredLoss accrued.amount loss.net) cut asOf).mapError Issue.damages
    return due - sumCredits rows .paidDamages
  return ⟨a.ref,a.currency,accrued,interest,damages⟩

def Claims.duties (c : Claims Key Party) (pay : Key → Nat → Act) :=
  let due := Money.paymentDuty c.ref.debtor c.ref.creditor (pay c.currency)
  (c.interest.map due,c.damages.map due)

end Obligations.Damages.DefaultInterest
