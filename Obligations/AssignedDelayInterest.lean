import Obligations.TransferredDefences
import Obligations.PerformanceTerm
import Obligations.InterestForUse

/-! Денежный пример со с. 222. Рассматривается заявленная сумма процентов
за просрочку по ст. 395 по той части, которая в течение периода принадлежит
предъявителю. Применимая ставка и срок основного платежа установлены в деле. -/
namespace Obligations.ClaimTransfer.Defences
open Surety (Moment)
open CurrencyClause (Nominal)
variable {Key Party Item : Type}

structure FailureToCooperate (Key Party : Type) where
  groundId : Key
  right : Key
  debtor : Party
  fromSeat : Seat Key
  creditor : Party
  /-- Последний день, когда кредитор должен был совершить необходимое действие. -/
  actionDue : Nat
  action : PerformanceTerm.Trigger
  /-- Когда должник узнал об отсутствии действия. Для возникновения
  самого возражения он также должен быть способен исполнить обязательство. -/
  debtorLearned : Option Moment
  actionNecessary : Bool
  couldOtherwisePay : Nat → Bool

def FailureToCooperate.blocks (f : FailureToCooperate Key Party) (day : Nat) : Bool :=
  f.actionNecessary && f.couldOtherwisePay day &&
    f.action.creditorActionStillMissing f.actionDue day

def FailureToCooperate.ground (f : FailureToCooperate Key Party) (cut : Moment) : Ground Key Party := Id.run do
  let first := (List.range (cut.day-f.actionDue)).map (fun offset => f.actionDue+1+offset) |>.find? f.blocks
  let arisen : Moment := ⟨first.getD (f.actionDue+1),0⟩
  let learned := f.debtorLearned.map (fun t => if t.before arisen then arisen else t)
  return ⟨f.groundId,f.right,f.debtor,f.fromSeat,f.creditor,arisen,learned,first.isSome⟩

structure InterestClaim where
  dueAtClose : Nat
  fromExclusive : Nat
  throughDay : Nat
  /-- Конец операционного дня выписки. Оплата в день начисления
  уменьшает базу со следующего дня. -/
  close : Nat
  /-- Год и применимая годовая ставка по ст. 395, в базисных пунктах. -/
  calendar : Nat → InterestForUse.Year × Option Nat

structure InterestReview where
  defence : Outcome
  excluded : Nominal
  remainingDemand : Nominal
  deriving DecidableEq

def InterestReview.claimed (r : InterestReview) := InterestForUse.add r.excluded r.remainingDemand

/-- Остаток заявления после проверки данного возражения. Другие возражения
и самостоятельная проверка основания взыскания остаются возможными. -/
def reviewInterest [DecidableEq Key] [DecidableEq Party] [DecidableEq Item] (chain : Series Key Party Item)
    (f : FailureToCooperate Key Party) (claimant : Party) (cut : Moment) (bill : InterestClaim)
    (record : Record Key Party := {}) : Except Problem InterestReview := do
  if !chain.base.claim.monetary then throw .interestBase
  if bill.throughDay < bill.fromExclusive || cut.before ⟨bill.throughDay,bill.close⟩ then throw .accrualPeriod
  let status ← assess chain (f.ground cut) claimant cut record
  if status = .wrongClaim || status = .noTitle then throw .interestBase
  let start := Moment.mk (max bill.fromExclusive bill.dueAtClose) bill.close
  let steps ← (chain.transfersAt ⟨bill.throughDay,bill.close⟩).mapError Problem.transfer
  if steps.any (fun s => start.before s.proposal.move.effective) then throw .interestBase
  let mut excluded : Nominal := 0
  let mut remaining : Nominal := 0
  for day in [bill.fromExclusive+1:bill.throughDay+1] do
    if day ≤ bill.dueAtClose then continue
    let opening := Moment.mk (day-1) bill.close
    let a := (← (chain.atTime opening).mapError Problem.transfer).account
    if a.holder != claimant then throw .interestBase
    let balance := a.holderBalance
    if balance = 0 then continue
    let (year,rate) := bill.calendar day
    let some bps := rate | throw .rate
    let interest := InterestForUse.dailyAmount balance bps year
    if (status = .preserved || status = .own) && f.blocks day then
      excluded := InterestForUse.add excluded interest
    else remaining := InterestForUse.add remaining interest
  return ⟨status,excluded,remaining⟩

theorem mustBeAbleToPay (f : FailureToCooperate Key Party) (day : Nat) (unable : f.couldOtherwisePay day = false) :
    f.blocks day = false := by simp [FailureToCooperate.blocks,unable]

end Obligations.ClaimTransfer.Defences
