import Audit.Trial272.Kernel
import Audit.BookClockAdvance
import Audit.BookClockDemand
import Audit.EarlyPerformanceConsistency

namespace Obligations.Audit.Trial272.Maturity
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PerformanceTerm BookClock

namespace P032
/- 2.8/1 · 63:3 · Obligations.Audit.BookClock.advance_dates
Срок продавца 20 перед покупателем 10 после двух взносов
Сарбаш, начало по полному авансу. Даты исполнения и перенос выходного заданы в реконструкции.
Две вещи по 5, цена 10. В день 3 внесено 6. Срок продавцу семь календарных дней после доплаты. Закрыты 13 и 14. Поставки к срезу нет. Просрочка в таблице означает пропущенные дни после крайней даты, без оценки ответственности.
Поля фактов · day:доплата;amt:сумма доплаты;cut:срез
Поля ведомости · received:аванс;start:начало;last:крайний день;late:пропущено
При недостаче единицы срок ещё не определён. Доплаты в дни 6 и 7 дают разные начала с общим окончанием 15 из-за двух закрытых дней.
Вина, перенос риска и дополнительные требования не определялись. -/
def docketKey : String := "Срок продавца 20 перед покупателем 10 после двух взносов"

def inputs : List Input :=
  [hearing docketKey [6,4] 16 20 0,
   hearing docketKey [6,3] 16 20 0,
   hearing docketKey [5,4] 16 20 0,
   hearing docketKey [7,4] 16 20 0,
   hearing docketKey [6,4] 5 20 0,
   hearing docketKey [6,4] 6 20 0,
   hearing docketKey [6,4] 15 20 0]

def actual (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let amt := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let x : ReciprocalPerformance.Exchange Nat Nat := ⟨20,10,2,5,by decide,by decide,id,id⟩
  let j : ReciprocalPerformance.Journal := [⟨.customer,3,6⟩,⟨.customer,day,amt⟩]
  let n := ReciprocalPerformance.supplied x j .customer cut
  match due x j .provider cut ⟨[13,14]⟩ generalDemand with
  | .ok (.determined w) => one [n,w.first,w.last,cut-w.last]
  | .ok .awaitingEvent => one [n,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let amt := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let n := if cut < day then 6 else 6+amt
  let endDay := if day == 5 then 12 else 15
  if n < 10 then one [n,0,0,0] else one [n,day+1,endDay,cut-endDay]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [received,start,last,late] =>
    (received == 10 || start+last+late == 0) && last != 13 && last != 14 && start ≤ last
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[10,7,15,1]],[[9,0,0,0]],[[10,6,12,4]],[[10,8,15,1]],[[6,0,0,0]],[[10,7,15,0]],[[10,7,15,0]]] := by
  rw [trial.replay checked]
  rfl
end P032

namespace P033
/- 2.8/2 · 65:30 · Obligations.Audit.BookClock.demand_schedule
Долг 7 до востребования, предложение 10 и отказ 20
Сарбаш о востребовании. Общее окно в семь дней. Отдельно право должника на инициативу.
Дни рабочие. Разумный срок ожидания запроса истекает в день 4. В день среза 10 предлагает всё, 20 без основания отказывает. Запрос 0 означает недоставку.
Поля фактов · msg:получено;cut:срез
Поля ведомости · firstDay:начало;lastDay:окончание;delay:просрочка кредитора по инициативе
Полученное требование запускает срок на следующий день. Будущее письмо его не запускает. После дня 4 при молчании отказ может повлечь просрочку кредитора.
Отсутствие оценки по этому специальному основанию не исключает иных причин просрочки. -/
def docketKey : String := "Долг 7 до востребования, предложение 10 и отказ 20"

def inputs : List Input :=
  [hearing docketKey [5] 5 20 0,
   hearing docketKey [6] 5 20 0,
   hearing docketKey [0] 5 20 0,
   hearing docketKey [0] 4 20 0,
   hearing docketKey [6] 6 20 0,
   hearing docketKey [5] 4 20 0,
   hearing docketKey [5] 12 20 0]

def actual (ev : Input) : Outcomes :=
  let msg := ev.history.2.getD 0 0
  let cut := ev.cut.day
  let d : UnilateralExercise.Delivery := if msg == 0 then .undelivered else .received msg
  let t := Term.onDemand d generalDemand
  let late := bit (t.creditorDelayOnRefusal cut 4 false true true)
  match t.schedule {} cut with
  | .determined w => one [w.first,w.last,late]
  | .awaitingDemand => one [0,0,late]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let msg := ev.history.2.getD 0 0
  let cut := ev.cut.day
  if msg == 0 || cut < msg then one [0,0,bit (cut≥5)] else one [msg+1,msg+7,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [firstDay,lastDay,delay] =>
    if firstDay == 0 then lastDay == 0 else lastDay == firstDay+6 && delay == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[6,12,0]],[[0,0,1]],[[0,0,1]],[[0,0,0]],[[7,13,0]],[[0,0,0]],[[6,12,0]]] := by
  rw [trial.replay checked]
  rfl
end P033

namespace P034
/- 2.9/§ · 67:41 · Obligations.Audit.EarlyPerformanceConsistency.setoff_at_offer
Раннее заявление 30 о зачёте против цены 7
Сарбаш о досрочном исполнении, связь с зачётом по гл. 6. Готовность требований датирована по существующей модели.
Покупатель 10, продавец 20, плательщик 30 действует по известному возложению. Предпринимательская продажа за 100 копеек. Период 8–10, возникновение 2. Встречные 60 готовы в день 4. Заявление доставлено в день среза. Запрет проверяется отдельно от допустимого момента исполнения.
Поля фактов · permit:обычай разрешает досрочное;cut:день предложения;banN:запрет зачёта
Поля ведомости · early:слишком рано;effective:дата зачёта;used:сумма;price:остаток цены;active:остаток встречного
При разрешении на день 7 засчитываются 60 со дня 4, без него зачёт возможен с 8. В день 8 сумма одинакова, дата начала различна. Самостоятельный запрет сохраняет обе суммы даже при допустимом досрочном исполнении.
Наличие разрешения обычая установлено извне. Недобросовестность отказа не выводится из одного времени. -/
def docketKey : String := "Раннее заявление 30 о зачёте против цены 7"

def inputs : List Input :=
  [hearing docketKey [1,0] 7 20 0,
   hearing docketKey [0,0] 7 20 0,
   hearing docketKey [0,0] 8 20 0,
   hearing docketKey [1,0] 8 20 0,
   hearing docketKey [0,0] 10 20 0,
   hearing docketKey [1,0] 4 20 0,
   hearing docketKey [1,1] 7 20 0,
   hearing docketKey [0,1] 7 20 0,
   hearing docketKey [0,1] 8 20 0]

open TimingOfSale
def goods : PaymentAllocation.Sales Nat Nat Nat :=
  ⟨20,10,⟨7,71,1,10,.unsecured⟩,⟨8,81,2,6,.unsecured⟩,by decide⟩
def base : SubstitutePerformance.Case goods :=
  ⟨⟨goods.opening,{},{}⟩,.first,30,by decide,by decide,⟨.money false,.creditorKnewOrShouldKnow,.absent,false,true⟩,⟨false,rfl⟩,.statutoryTransfer,none⟩

def actual (ev : Input) : Outcomes :=
  let permit := ev.history.2.getD 0 0
  let banN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let w : Window := ⟨8,10,by decide⟩
  let pol := EarlyPolicy.betweenBusinesses (if on permit then some .custom else none)
  let c := withPaymentPeriod base w rfl 2 (by decide) pol
  let z : SubstitutePerformance.Setoff c := ⟨60,4,.received cut,on banN⟩
  let e := z.eventAsOf cut
  let amount := e.elim 0 RecipientPayment.AmountOnDay.amount
  one [bit (TimingOfSale.classify w pol cut == .earlyWithoutRight),e.elim 0 RecipientPayment.AmountOnDay.day,amount,c.total-amount,z.remainingActive cut]

def separate (ev : Input) : Outcomes :=
  let permit := ev.history.2.getD 0 0
  let banN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if permit == 0 && cut < 8 then one [1,0,0,100,60] else if on banN then one [0,0,0,100,60] else one [0,8-4*permit,60,40,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let banN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  match sheet with
  | [early,effective,used,price,active] =>
    price+used == 100 && active+used == 60 && effective ≤ cut && used+60*max early banN == 60
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,4,60,40,0]],[[1,0,0,100,60]],[[0,8,60,40,0]],[[0,4,60,40,0]],[[0,8,60,40,0]],[[0,4,60,40,0]],[[0,0,0,100,60]],[[1,0,0,100,60]],[[0,0,0,100,60]]] := by
  rw [trial.replay checked]
  rfl
end P034

end Obligations.Audit.Trial272.Maturity
