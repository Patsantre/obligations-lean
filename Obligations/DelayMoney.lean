import Obligations.Delay
import Obligations.MonetaryRecovery

namespace Obligations.Delay
open Damages
open Surety (Moment)
open CurrencyClause (Nominal)
open Subsidiary (Portion)
variable {Key Party : Type}

/-- Проценты за пользование суммой займа и проценты за просрочку читают
один график и одни препятствия. Для дневного расчёта orderInDay задаёт
юридически значимую границу дня; в примерах препятствия действуют полные дни. -/
def Case.bindAccount [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (a : DefaultInterest.Account Key Party) (orderInDay : Nat → Nat := fun _ => 0) :
    Except (DefaultInterest.Issue Key) (DefaultInterest.Account Key Party) := do
  if a.ref != c.schedule.ref then throw .scope
  let adjust := fun (interest : Bool) (day : Nat) (asOf : Moment) (opening : Nat) => do
    let atTime : Moment := ⟨day,orderInDay day⟩
    let (_,raw) := c.schedule.portions .atEvent atTime
    if raw.hi-raw.lo != opening then throw .scope
    let p ← (c.position c.whole atTime asOf).mapError DefaultInterest.Issue.damages
    let some n := (if interest then p.interestExcluded else p.debtorDelay).exact | throw (.responsibility day)
    return if interest then p.pastDue-n else n
  if a.baseDuringDelay.isSome then throw .scope
  return {a with baseDuringDelay := some adjust}

/-- Денежная база пени — просроченная часть основного долга. Временно
исключённый день не прекращает всю последовательность. При полном отсутствии
просрочки за этот день исключается также разовый штраф. -/
def Case.penaltyIncident [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (i : Penalty.Incident Key Party) (cut asOf : Moment) (orderInDay : Nat → Nat := fun _ => 0) :
    Except (Issue Key) (Penalty.Incident Key Party) := do
  let r := c.schedule.ref
  if i.debtId != r.duty || i.debtor != r.debtor || i.creditor != r.creditor then throw .scope
  if asOf.before cut then throw .chronology
  if c.schedule.completeThrough.before cut then throw .incomplete
  let mut days : List (Nat × (Nat × Penalty.Liability)) := []
  for day in [r.occurred.day:cut.day+1] do
    let some opening := i.breachOn day | continue
    let atTime : Moment := ⟨day,orderInDay day⟩
    let (_,raw) := c.schedule.portions .atEvent atTime
    if raw.hi-raw.lo != opening then throw .scope
    if i.responsibleOn day == .excused then
      days := (day,0,Penalty.Liability.excused) :: days
      continue
    let p ← c.position c.whole atTime asOf
    let some base := p.debtorDelay.exact | throw .penaltyEvidence
    days := (day,base,if base == 0 then .excused else i.responsibleOn day) :: days
  return {i with
    breachOn := fun day => (days.lookup day).map Prod.fst,
    responsibleOn := fun day => ((days.lookup day).map Prod.snd).getD .unknown}

/-- Договорная плата за пользование фактическим остатком. Функция dayCharge
задаёт ставку и календарь конкретного займа. Округление — после суммирования. -/
def Case.useInterest [DecidableEq Key] [DecidableEq Party] (c : Case Key Party)
    (fromExclusive throughDay : Nat) (asOf : Moment) (dayCharge : Nat → Nat → Except (Issue Key) Nominal)
    (rounding := CurrencyClause.Rounding.exact) (orderInDay : Nat → Nat := fun _ => 0) :
    Except (Issue Key) Nat := do
  if throughDay < fromExclusive || asOf.day < throughDay then throw .chronology
  let mut amount : Nominal := 0
  for day in [fromExclusive+1:throughDay+1] do
    let p ← c.position c.whole ⟨day,orderInDay day⟩ asOf
    let some stopped := p.creditorDefault.exact | throw .interestEvidence
    let base := p.outstanding-stopped
    if base > 0 then amount := InterestForUse.add amount (← dayCharge day base)
  (amount.quote .one rounding).mapError (fun _ => Issue.interestEvidence)

end Obligations.Delay
