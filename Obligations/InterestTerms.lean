import Obligations.DefaultInterest

/-! Сарбаш, гл. 5, § 4, пп. 5–6. Проценты, срок уплаты которых наступил,
берутся из истории этого же долга. Суд определяет сумму снижения. -/
namespace Obligations.Damages.DefaultInterest
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
variable {Key Party : Type}

inductive CompoundBasis (Key : Type) where
  | statute (provision : Key)
  | agreement (clause : Key) (businessOfBoth : Evidence)

structure CompoundTerms (Key Party : Type) where
  ref : Ref Key Party
  basis : CompoundBasis Key
  applicable : Evidence
  /-- В эти даты по закону или договору к концу дня созревает начисленная
  сумма. Состояние на следующий день учитывает все её фактические оплаты. -/
  dueAtClose : Nat → Bool
  onOverdueInterest : Nat → Penalty.Liability

def CompoundTerms.allowed [DecidableEq Key] [DecidableEq Party] (t : CompoundTerms Key Party)
    (r : Ref Key Party) (asOf : Moment) : Except (Issue Key) Bool := do
  if t.ref != r then throw .scope
  let applies := t.applicable.atTime asOf
  let business := match t.basis with
    | .statute _ => some true
    | .agreement _ both => both.atTime asOf
  if applies == some false || business == some false then return false
  if applies == some true && business == some true then return true
  throw .compoundEvidence

private def liableBase (day n : Nat) (liability : Penalty.Liability) : Except (Issue Key) Nat := do
  if n == 0 then return 0
  match liability with
  | .liable => return n
  | .excused => return 0
  | .unknown => throw (.responsibility day)

/-- Судебно установленная дата изменения базы и часть снижения, отнесённая
к процентам, срок уплаты которых к началу этой даты уже наступил. -/
structure Rebase where
  fromDay : Nat
  maturedReduction : Nat

/-- Непогашенная часть созревших процентов на открытие дня. Выписка содержит
только платежи предыдущих дней. -/
abbrev MaturedBalance (Key Party : Type) := File Key Party → Moment → Nat → Except (Issue Key) Nat

private def Account.compounded [DecidableEq Key] [DecidableEq Party] (a : Account Key Party)
    (f : File Key Party) (t : CompoundTerms Key Party) (cut asOf : Moment) (ordinaryOnly : Bool)
    (balanceAt : MaturedBalance Key Party) (correction : Option (Rebase × Nat) := none) :
    Except (Issue Key) Accrued := do
  let mut principalOpen := true
  let mut matured := 0
  let mut satisfied := 0
  let mut out : Accrued := {}
  let last := min cut.day (a.shorterThrough.getD cut.day)
  for day in [a.ref.occurred.day:last+1] do
    if let some (j,delta) := correction then
      if day == j.fromDay then
        if j.maturedReduction > min delta matured ||
            (matured+delta-j.maturedReduction)*out.exact.denominator > out.exact.numerator then
          throw .invalidReduction
        matured := matured-j.maturedReduction
        out := {out with exact := out.exact.subtract (.whole delta)}
    let opening := (a.incident.breachOn day).getD 0
    if opening == 0 then principalOpen := false
    let eligible ← if !principalOpen || a.incident.responsibleOn day == .excused then pure 0
      else a.eligibleBase true day asOf opening
    let principal ← liableBase day eligible (a.incident.responsibleOn day)
    let mut arrears := 0
    if matured > 0 then
      let past := {f with receipts := f.receipts.filter (·.when.day < day)}
      let otherPayments := past.receipts.any fun r => r.ref == f.ref && r.amount > 0 &&
        (r.credit == .paidDamages || r.credit == .paidPenalty)
      if otherPayments then
        let remaining ← balanceAt past ⟨day,0⟩ matured
        satisfied := max satisfied (matured - remaining)
      else
        let rows ← (past.entries cut asOf (· == .paidInterest395)).mapError Issue.damages
        satisfied := sumCredits rows .paidInterest395
      arrears ← liableBase day (matured - satisfied) (t.onOverdueInterest day)
    if principal + arrears > 0 then
      out := out.addDay day (← a.charge day (principal + arrears) ordinaryOnly)
    if t.dueAtClose day then
      let settled ← out.close a.rounding
      matured := settled.amount
      -- По принятому в деле правилу округления созревшая сумма выражена в копейках.
      out := {settled with exact := .whole matured}
  out.close a.rounding

inductive FloorBase where | principal | permittedCompound

structure InterestReview (Key Party : Type) where
  ref : Ref Key Party
  currency : Key
  through : Moment
  known : Moment
  /-- Заявление исходит от должника и охватывает данный период. -/
  onDebtorMotion : Bool
  clearlyDisproportionate : Bool
  awarded : Nat
  /-- Если менялась также база, суд установил порядок сравнения по п. 6. -/
  compoundFloor : Option FloorBase := none
  rebase : Option Rebase := none

structure Pricing (Key Party : Type) where
  compound : Option (CompoundTerms Key Party) := none
  review : Option (InterestReview Key Party) := none

structure Priced where
  accrued : Accrued
  awarded : Nat
  deriving DecidableEq

def checkFloor (floor proposed : Nat) : Except (Issue Key) Nat :=
  if proposed < floor then .error (.belowFloor floor) else .ok proposed

theorem acceptedAwardMeetsFloor {floor proposed n : Nat}
    (accepted : checkFloor (Key := Key) floor proposed = .ok n) : floor ≤ n := by
  unfold checkFloor at accepted
  split at accepted
  · contradiction
  · cases accepted
    omega

private def Account.priceFor [DecidableEq Key] [DecidableEq Party] (a : Account Key Party)
    (f : File Key Party) (compound : Option (CompoundTerms Key Party)) (review : Option (InterestReview Key Party))
    (cut asOf : Moment) (balanceAt : MaturedBalance Key Party) : Except (Issue Key) Priced := do
  let accrue := fun (atCut : Moment) (ordinary : Bool) =>
    match compound with
    | some t => a.compounded f t atCut asOf ordinary balanceAt
    | none => a.accrued atCut asOf ordinary
  let gross ← accrue cut false
  let some j := review | return ⟨gross,gross.amount⟩
  if j.ref != a.ref || j.currency != a.currency then throw .scope
  if j.known.before j.through || j.through.before a.ref.occurred then throw .chronology
  if asOf.before j.known then return ⟨gross,gross.amount⟩
  if cut.before j.through then throw .reviewPeriod
  let period ← accrue j.through false
  if j.awarded == period.amount then return ⟨gross,gross.amount⟩
  if !j.onDebtorMotion || !j.clearlyDisproportionate || period.amount < j.awarded then throw .invalidReduction
  -- Если ставка установлена законом, договор мог добавить только проценты
  -- на проценты. Сумма за основной долг за рассматриваемый период защищена.
  let mut statutoryPrincipal := 0
  if !(a.special matches some (.agreement _,_)) then
    if !compound.any (fun t => t.basis matches .agreement _ _) then throw .invalidReduction
    statutoryPrincipal := (← a.accrued j.through asOf).amount
    if period.amount ≤ statutoryPrincipal then throw .invalidReduction
  let floor ← match compound with
    | none => a.accrued j.through asOf true
    | some t =>
      if t.basis matches .statute _ then accrue j.through true
      else match j.compoundFloor with
        | some .principal => a.accrued j.through asOf true
        | some .permittedCompound => accrue j.through true
        | none =>
          let simple ← a.accrued j.through asOf true
          let compounded ← accrue j.through true
          if simple.amount != compounded.amount then throw .reviewEvidence
          pure simple
  let awarded ← checkFloor (max floor.amount statutoryPrincipal) j.awarded
  let delta := period.amount-awarded
  if let some t := compound then
    if j.through.day < cut.day && (gross.lastCharged.any (· > j.through.day)) then
      let some rebase := j.rebase | throw .reviewEvidence
      if rebase.fromDay ≤ j.through.day || rebase.maturedReduction > delta then throw .invalidReduction
      if rebase.fromDay ≤ min cut.day (a.shorterThrough.getD cut.day) then
        let adjusted ← a.compounded f t cut asOf false balanceAt (some (rebase,delta))
        return ⟨gross,adjusted.amount⟩
  return ⟨gross,gross.amount-delta⟩

/-- При неизвестной допустимости капитализации сравниваем оба правовых
исхода на дату среза, включая действие уже известного судебного решения. -/
def Account.price [DecidableEq Key] [DecidableEq Party] (a : Account Key Party) (f : File Key Party)
    (terms : Pricing Key Party) (cut asOf : Moment) (maturedBalance : Option (MaturedBalance Key Party) := none) :
    Except (Issue Key) Priced := do
  if a.ref != f.ref || a.currency != f.market.currency then throw .scope
  if asOf.before cut then throw .chronology
  if f.completeThrough.before cut then throw .incomplete
  if !(← a.hasDelay cut asOf) then return ⟨{},0⟩
  let balanceAt := maturedBalance.getD fun past opening due => do
    let mut rule := Penalty.DamagesRule.chooseLoss
    let mut fine := 0
    if let some p := past.penalty then
      if p.ref != a.ref || p.currency != a.currency then throw .scope
      if opening.before p.accruedThrough || asOf.before p.known ||
          p.known.before p.accruedThrough || p.accruedThrough.before a.ref.occurred then throw .penaltyTerms
      rule := p.rule
      fine := p.decision.awarded
    let sums := PenaltyRecovery.settleAmounts past (.ok true) rule (.ok fine) (.ok due) opening asOf true
    sums.interest.mapError Issue.damages
  let price := fun compound => a.priceFor f compound terms.review cut asOf balanceAt
  let some t := terms.compound | return ← price none
  if t.ref != a.ref then throw .scope
  -- Созревание в конце последнего дня впервые изменит базу завтра.
  let last := min cut.day (a.shorterThrough.getD cut.day)
  let first := a.ref.occurred.day
  if !(List.range (last-first)).any (fun n => t.dueAtClose (first+n)) then return ← price none
  match t.allowed a.ref asOf with
  | .ok true => price (some t)
  | .ok false => price none
  | .error .compoundEvidence =>
    match price none, price (some t) with
    | .ok x, .ok y => if x == y then return x else throw .compoundEvidence
    | .error x, .error y => if x == y then throw x else throw .compoundEvidence
    | _, _ => throw .compoundEvidence
  | .error why => throw why

end Obligations.Damages.DefaultInterest
