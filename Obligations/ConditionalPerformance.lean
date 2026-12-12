import Obligations.PerformanceTerm
import Obligations.InterestForUse

/-! Сарбаш, гл. 2, § 25, с. 111–114. Последствие условия зависит от того,
что именно предусмотрели стороны. Дни оцениваются после событий этого дня. -/
namespace Obligations.ConditionalPerformance
open PerformanceTerm UnilateralExercise

inductive Condition where
  | occurrence (fact : Trigger)
  /-- При условии о несовершении действия до конца указанного дня требуется
  подтверждённая история действия за весь период. -/
  | omission (lastDay : Nat) (action : Trigger) (recordsCompleteThrough : Option Nat)

inductive Status where
  | waiting | failed | evidenceMissing | met (onDay : Nat)
  deriving DecidableEq

def Condition.status (c : Condition) (asOf : Nat) : Status :=
  match c with
  | .occurrence fact =>
    match fact.dateAsOf asOf with
    | some day => .met day
    | none =>
      if fact.ruling.any (fun r => r.availableOn ≤ asOf && r.recognizedOccurrence.isNone)
      then .failed else .waiting
  | .omission last action complete =>
    if (action.dateAsOf asOf).any (· ≤ last) then .failed
    else if asOf < last then .waiting
    else if complete.any (last ≤ ·) then .met last else .evidenceMissing

/-- Реконструкция для оценки отрицательного условия: решение может
установить отсутствие любого подходящего действия по указанную дату.
Решение лишь об одном акте остаётся записью в Trigger.ruling. -/
structure AbsenceFinding where
  availableOn : Nat
  coversThrough : Nat
  historical : coversThrough ≤ availableOn

/-- Подтверждение полноты или судебное установление отсутствия за весь
период. В каждой записи различаются дата доступности и конец охвата. -/
def omissionAt (last : Nat) (action : Trigger) (findings : List AbsenceFinding)
    (day : Nat) : Condition :=
  let complete := findings.any fun f => f.availableOn ≤ day && last ≤ f.coversThrough
  .omission last action (if complete then some last else none)

inductive Issue where
  | conditionFailed | evidenceMissing
  deriving DecidableEq

/-- Действующая оговорка делает исходную обязанность подлежащей исполнению
в согласованный срок после события (например, предъявления счёта).
Календарь, перенос и история исполнения те же, что в § 8. -/
def schedule (c : Condition) (time : Allowance) (cal : Calendar) (asOf : Nat) :
    Except Issue Schedule :=
  match c.status asOf with
  | .met day => .ok (.determined (time.window cal day))
  | .evidenceMissing => .error .evidenceMissing
  | .failed => .error .conditionFailed
  | .waiting => .ok .awaitingEvent

/-- Сначала должно возникнуть право на отказ. Затем требуется надлежащее
уведомление по ст. 450.1. Оговорка проверяется также по правилам § 4.
До наступления условия заявление в данном договоре не допускается. -/
def exerciseDay {Party Act : Type} (c : Condition) (a : Agreement Party Act)
    (notice : Notice a) (asOf : Nat) : Except Issue (Option Nat) := do
  let status := c.status asOf
  if status = .evidenceMissing then throw .evidenceMissing
  let .met triggerDay := status | return none
  let some received := notice.delivery.day | return none
  let some effective := a.effectiveDay notice | return none
  return if triggerDay ≤ received ∧ effective ≤ asOf then some effective else none

/-- Действующая оговорка позволяет пропустить конкретный период поставки
при заблаговременном уведомлении. Срок предупреждения задан договором.
Проверка производится к началу периода, с учётом уже доставленных извещений. -/
def skipPeriod (period namedPeriod advanceDays : Nat) (notice : Delivery) (asOf : Nat) : Bool :=
  period = namedPeriod && notice.day.any (fun d => d ≤ asOf && d + advanceDays ≤ period)

/-- Согласованные параметры права покупки. Отдельно потребуется его
осуществление. Способ оформления перехода доли зависит от вида участия. -/
structure PurchaseRight (Party Asset : Type) where
  holder : Party
  seller : Party
  stake : Asset
  price : Nat
  deriving DecidableEq

def availablePurchase {Party Asset : Type} (right : PurchaseRight Party Asset)
    (vote : Condition) (asOf : Nat) : Except Issue (Option (PurchaseRight Party Asset)) :=
  match vote.status asOf with
  | .met _ => .ok (some right)
  | .evidenceMissing => .error .evidenceMissing
  | _ => .ok none

/-- Один оговорённый пересмотр ставки кредита. Падение показателя ЦБ
уменьшает договорную ставку в той же пропорции. Результат может составлять
дробное число базисных пунктов, которое сохраняется при начислении. -/
structure RateReview where
  originalLoanBps : Nat
  originalIndexBps : Nat
  positiveIndex : 0 < originalIndexBps
  revisedIndexBps : Nat
  change : Trigger

def RateReview.rateAt (r : RateReview) (day assessedThrough : Nat) : CurrencyClause.Nominal :=
  if !(r.change.dateAsOf assessedThrough).any (· ≤ day) || r.originalIndexBps ≤ r.revisedIndexBps
  then .whole r.originalLoanBps
  else .reduced (r.originalLoanBps * r.revisedIndexBps) r.originalIndexBps r.positiveIndex

def RateReview.interest (r : RateReview) (principal fromExclusive throughDay : Nat)
    (year : Nat → InterestForUse.Year) :=
  InterestForUse.accrueDays fromExclusive throughDay fun day => do
    return InterestForUse.dailyAmountAtRate principal (r.rateAt day throughDay) (year day)

inductive SecuredLoan where
  | consumer | nonbusinessMortgage | other
  deriving DecidableEq

/-- Только условие о досрочном возврате из-за снижения стоимости залога.
Иные основания акселерации проверяются отдельно. -/
def accelerationByPriceDrop (kind : SecuredLoan) (individualPledgor otherwiseValid : Bool)
    (drop : Trigger) (asOf : Nat) : Bool :=
  otherwiseValid && !(individualPledgor && kind != .other) && (drop.dateAsOf asOf).isSome

/-- Казус музыканта в прочтении Сарбаша. Выступление состоялось, вознаграждение
и добровольная премия за понравившееся исполнение предусмотрены отдельно. -/
structure Concert (Party : Type) where
  organizer : Party
  musician : Party
  fee : Nat
  bonus : Nat

def Concert.compellable {Party : Type} (c : Concert Party) (feePaid : Nat) :
    Option (Obligation Party Nat) :=
  Money.paymentDuty c.organizer c.musician id (c.fee - feePaid)

/-- Сколько добровольно уплаченного покрывает именно оговорка о премии.
Другие основания возврата денег остаются предметом самостоятельной проверки. -/
def Concert.bonusWithBasis {Party : Type} (c : Concert Party) (liked : Bool) (paidAsBonus : Nat) : Nat :=
  if liked then min paidAsBonus c.bonus else 0

end Obligations.ConditionalPerformance
