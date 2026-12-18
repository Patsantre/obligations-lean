import Audit.Trial272.Kernel
import Audit.BookDoubleSymmetry
import Audit.BookDoubleTests

namespace Obligations.Audit.Trial272.Double
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open EarnestMoney EarnestMoney.Settlement

namespace P156
/- 3.26/1 · 201:32 · Obligations.Audit.BookDouble.standard
По договору покупки клиент передал магазину 50 как задаток в день 1. В день 2 происходит одно событие. На день 3 платежей во исполнение последствий нет · Прекращение до исполнения и простая задержка
Сарбаш. Возврат, удержание и отсутствие окончательного расчёта по одной просрочке различаются.
Событие 0 соглашение, 1 невозможность, 2 задержка, 3 неисполнение клиентом, 4 магазином. Флаг начала 0 не начато, 1 начато без распределения, 2 сведения отсутствуют. Убытки при нарушении 80.
Поля фактов · cause:событие;started:иное исполнение
Поля ведомости · status:1 расчёт 2 нет закрытия 3 нужно распределение 4 нужны сведения;returned:возврат;kept:удержано;sanction:доплата;loss:убытки сверх
До иного исполнения оба нейтральных основания возвращают 50. Простая задержка не завершает дело. При начале исполнения без разделения сумм требуется уточнение.
За пределами фрагмента остаётся расчёт цены за уже принятое. Нули при статусах 2–4 не определяют итоговое имущественное положение. -/
def docketKey : String := "По договору покупки клиент передал магазину 50 как задаток в день 1. В день 2 происходит одно событие. На день 3 платежей во исполнение последствий нет · Прекращение до исполнения и простая задержка"

def inputs : List Input :=
  [hearing docketKey [0,0] 3 3 0,
   hearing docketKey [1,0] 3 3 0,
   hearing docketKey [2,0] 3 3 0,
   hearing docketKey [3,0] 3 3 0,
   hearing docketKey [4,0] 3 3 0,
   hearing docketKey [0,1] 3 3 0,
   hearing docketKey [0,2] 3 3 0]

def actual (ev : Input) : Outcomes :=
  let cause := ev.history.2.getD 0 0
  let started := ev.history.2.getD 1 0
  let e : Cause String := match cause with | 0 => .agreement | 1 => .impossibility416 | 2 => .delay | 3 => BookDouble.giver | _ => BookDouble.taker
  let f := {BookDouble.facts .ordinary none none with otherPerformanceStarted := if started==2 then none else some (on started)}
  match BookDouble.read e f with
  | .ok (some (a,b,c,.ok d)) => one [1,a,b,c,d]
  | .ok none => one [2,0,0,0,0]
  | .error .division => one [3,0,0,0,0]
  | .error .started => one [4,0,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let cause := ev.history.2.getD 0 0
  let started := ev.history.2.getD 1 0
  if started>0 then one [2+started,0,0,0,0] else if cause==2 then one [2,0,0,0,0] else
  let retention := 50*bit (cause==3)
  one [1,50-retention,retention,50*bit (cause==4),30*bit (cause≥3)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,returned,kept,sanction,_] =>
    returned+kept==50*bit (status==1) && sanction*kept==0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,50,0,0,0]],[[1,50,0,0,0]],[[2,0,0,0,0]],[[1,0,50,0,30]],[[1,50,0,50,30]],[[3,0,0,0,0]],[[4,0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P156

namespace P157
/- 3.26/2 · 202:19 · Obligations.Audit.BookDouble.outcomes
По договору покупки клиент передал магазину 50 как задаток в день 1. В день 2 происходит одно событие. На день 3 платежей во исполнение последствий нет · Половинная санкция, нарушитель и непокрытая потеря
Сарбаш о зачёте задатка в убытки. Для сниженной санкции раздельно проверены две реконструкции. Автору выбор между ними не приписан.
Размер 50, согласовано сокращение вдвое при доказанном отсутствии умысла. Неисполнение вменено одной стороне. Режим 0 основание зачёта не выбрано, 1 задаток, 2 присуждённая санкция.
Поля фактов · giver:нарушил давший;lost:убытки;absence:исключён умысел;mode:база покрытия
Поля ведомости · capital:капитал к возврату;retained:удержано;added:доплата;known:известны убытки сверх;damages:сверх;economic:итог санкции и убытков при известности
При убытках 80 и санкции 25 получаются 55 либо 80. Смена виновного сохраняет экономический итог, меняет возврат и доплату. При убытках 20 обе базы их покрывают.
При несовпадающих базах без трактовки итог открыт. Проверены две модели соглашения. -/
def docketKey : String := "По договору покупки клиент передал магазину 50 как задаток в день 1. В день 2 происходит одно событие. На день 3 платежей во исполнение последствий нет · Половинная санкция, нарушитель и непокрытая потеря"

def inputs : List Input :=
  [hearing docketKey [1,80,1] 3 3 1,
   hearing docketKey [0,80,1] 3 3 1,
   hearing docketKey [1,80,1] 3 3 2,
   hearing docketKey [0,80,1] 3 3 2,
   hearing docketKey [0,80,1] 3 3 0,
   hearing docketKey [0,80,0] 3 3 0,
   hearing docketKey [1,20,1] 3 3 1,
   hearing docketKey [1,20,1] 3 3 2]

def actual (ev : Input) : Outcomes :=
  let giver := ev.history.2.getD 0 0
  let lost := ev.history.2.getD 1 0
  let absence := ev.history.2.getD 2 0
  let mode := ev.reading
  let basis : Option OffsetBasis := match mode with | 1 => some .deposit | 2 => some .awardedSanction | _ => none
  let f := {BookDouble.facts BookDouble.half (some (on absence)) basis with provedLoss := lost}
  match BookDouble.read (if on giver then BookDouble.giver else BookDouble.taker) f with
  | .ok (some (a,b,c,.ok d)) => one [a,b,c,1,d,BookDouble.economic (on giver) 50 50 (b+c) d]
  | .ok (some (a,b,c,.error .offsetBasis)) => one [a,b,c,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let giver := ev.history.2.getD 0 0
  let lost := ev.history.2.getD 1 0
  let absence := ev.history.2.getD 2 0
  let mode := ev.reading
  let q := 50-25*absence
  let x := q*giver
  let base := if mode==2 then q else 50
  let ok := bit (mode>0 || q==50)
  let d := (lost-base)*ok
  one [50-x,x,q-x,ok,d,q*ok+d]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [capital,retained,added,known,damages,economic] =>
    capital+retained==50 && added*retained==0 && economic==known*(retained+added+damages)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[25,25,0,1,30,55]],[[50,0,25,1,30,55]],[[25,25,0,1,55,80]],[[50,0,25,1,55,80]],[[50,0,25,0,0,0]],[[50,0,50,1,30,80]],[[25,25,0,1,0,25]],[[25,25,0,1,0,25]]] := by
  rw [trial.replay checked]
  rfl
end P157

end Obligations.Audit.Trial272.Double
