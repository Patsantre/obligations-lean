import Audit.Trial272.Kernel
import Audit.BookRewardOrigin
import Audit.BookTextConduct
import Obligations.Basic

namespace Obligations.Audit.Trial272.Conduct
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

def keeps {E : Type} (seen : E → Bool) : Content E → Bool
  | .perform a => seen a
  | .refrain a => !seen a

theorem respect {E : Type} (s : E → Bool) (c : Content E) :
    keeps s c = true ↔ Content.Respected (fun a => s a = true) c := by
  cases c <;> simp [keeps,Content.Respected]

namespace P001
/- 1.1/1 · 9:28 · Obligations.openingDefeatsRestraint
Обещание продавца 10 не открывать магазин у покупателя 20
Сарбаш, воздержание в согласованном интервале. Замкнутые границы выбраны для примера.
Согласованный магазин 7. Период со дня 3 по день 12. Известно одно открытие. Проверка нарушения и того, может ли покупатель ссылаться на него.
Поля фактов · day:открытие;who:владелец;shop:номер магазина
Поля ведомости · kept:соблюдено;claimant:кто указывает на нарушение
Открытие продавцом на двенадцатый день нарушает запрет. Иной магазин, иное лицо и день за пределами периода его не нарушают.
Сумма возмещения из факта нарушения не следует. -/
def docketKey : String := "Обещание продавца 10 не открывать магазин у покупателя 20"

def inputs : List Input :=
  [hearing docketKey [12,10,7] 20 20 0,
   hearing docketKey [13,10,7] 20 20 0,
   hearing docketKey [3,10,7] 20 20 0,
   hearing docketKey [2,10,7] 20 20 0,
   hearing docketKey [12,30,7] 20 20 0,
   hearing docketKey [12,10,8] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let who := ev.history.2.getD 1 0
  let shop := ev.history.2.getD 2 0
  let done := fun n => n == shop && who == 10 && 3 ≤ day && day ≤ 12
  let holds := keeps done (.refrain 7)
  one [bit holds,if holds then 0 else 20]

def separate (ev : Input) : Outcomes :=
  let day := ev.history.2.getD 0 0
  let who := ev.history.2.getD 1 0
  let shop := ev.history.2.getD 2 0
  let out := day < 3 || day > 12 || shop != 7 || who != 10
  one [bit out,20*(1-bit out)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [kept,claimant] =>
    kept ≤ 1 && kept*20 + claimant == 20
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,20]],[[1,0]],[[0,20]],[[1,0]],[[1,0]],[[1,0]]] := by
  rw [trial.replay checked]
  rfl

theorem defeats (f : Nat → Bool) (h : f 7 = true) :
    keeps f (.refrain 7) ≠ true :=
  fun e => openingDefeatsRestraint (fun a => f a = true) 7 h ((respect _ _).mp e)
end P001

namespace P002
/- 1.1/2 · 12:31 · Obligations.Audit.BookReward.confirmed
Хозяин 20, нашедший 10 и два основания требования при возврате собаки
Сарбаш о награде и расходах. Даты, доказательства и суммы в реконструкции.
Объявление о награде 30 и содержание за 8 в день 2. В день 6 собаку возвращает нашедший. Сведения о возврате опубликованы в день 8. Оба вопроса рассматриваются отдельно без сложения. При пробеле показаны согласованные версии одного возврата.
Поля фактов · post:объявление;spent:затраты;finder:нашедший;cut:срез;seen:известно к
Поля ведомости · reward:награда 10;outlay:расходы 10;person:установлен получатель 10
Без объявления сохраняется требование расходов. Сведения о возврате действуют для двух оснований совместно. До дня возврата требования нет.
Мера понесённых и разумных расходов зафиксирована извне. Входы с неизвестностью ограничены двумя положительными первыми фактами. -/
def docketKey : String := "Хозяин 20, нашедший 10 и два основания требования при возврате собаки"

def inputs : List Input :=
  [hearing docketKey [1,1,10] 6 8 0,
   hearing docketKey [0,1,10] 6 8 0,
   hearing docketKey [1,0,10] 6 8 0,
   hearing docketKey [1,1,11] 6 8 0,
   hearing docketKey [1,1,10] 5 8 0,
   hearing docketKey [1,1,10] 6 7 0,
   hearing docketKey [1,1,10] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let post := ev.history.2.getD 0 0
  let spent := ev.history.2.getD 1 0
  let finder := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let evaluate := fun (k : BookReward.Kind) n b id =>
    let f : BookReward.File Nat := ⟨"dog",20,n,atDay 2,atDay 6,.decided (on b) (atDay 2),fun p => .decided (p == finder) (atDay 8)⟩
    Formation.assess (BookReward.origin f k id 10) (atDay cut) (atDay seen)
  let x := evaluate .reward 30 post "reward"
  let y := evaluate .expenses 8 spent "care"
  let versions := if x.isSome && y.isSome then [false] else [false,true]
  versions.map fun v =>
    let r := x.getD v
    let e := y.getD v
    [30 * bit r,8 * bit e,10 * bit (r || e)]

def separate (ev : Input) : Outcomes :=
  let post := ev.history.2.getD 0 0
  let spent := ev.history.2.getD 1 0
  let finder := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let denied := [0,0,0]
  let valid := [post*30,spent*8,10*bit (on post || on spent)]
  if cut < 6 then one denied else if seen < 8 then [denied,valid] else if finder == 10 then one valid else one denied

def balance (ev : Input) (sheet : Record) : Bool :=
  let post := ev.history.2.getD 0 0
  let spent := ev.history.2.getD 1 0
  match sheet with
  | [reward,outlay,person] =>
    reward ≤ 30*post && outlay ≤ 8*spent && person == 10*bit (reward+outlay>0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,8,10]],[[0,8,10]],[[30,0,10]],[[0,0,0]],[[0,0,0]],[[0,0,0],[30,8,10]],[[0,0,0],[30,8,10]]] := by
  rw [trial.replay checked]
  rfl
end P002

namespace P003
/- 1.1/3 · 16:4 · Obligations.Audit.BookText.all_six
Поведение участника 10 по сделке 7 в шести ситуациях
Сарбаш, каждый пример в полном контексте. Ключ события и код фазы заданы проектом.
Номер 0 — толкование в пользу составителя, 1 — требование обеспечения, 2 — залог подлежащего возврату, 3 — проверка доступа, 4 — предупреждение о кране, 5 — информирование о котле. Наблюдаем именно названное действие в фазе ситуации.
Поля фактов · index:ситуация;did:совершено;actor:лицо;deal:сделка
Поля ведомости · ok:соблюдено;liable:нарушитель;stage:0 заключение 1 исполнение 2 после
В первых трёх случаях действие самого участника нарушает запрет. В остальных случаях его отсутствие нарушает обязанность. Чужое действие не заменяет собственное.
Достаточность обстоятельств для выбора одной из шести ситуаций оценена извне. Санкция не рассчитана. -/
def docketKey : String := "Поведение участника 10 по сделке 7 в шести ситуациях"

def inputs : List Input :=
  [hearing docketKey [0,1,10,7] 20 20 0,
   hearing docketKey [0,0,10,7] 20 20 0,
   hearing docketKey [0,1,11,7] 20 20 0,
   hearing docketKey [0,1,10,8] 20 20 0,
   hearing docketKey [1,1,10,7] 20 20 0,
   hearing docketKey [1,0,10,7] 20 20 0,
   hearing docketKey [1,1,11,7] 20 20 0,
   hearing docketKey [1,1,10,8] 20 20 0,
   hearing docketKey [2,1,10,7] 20 20 0,
   hearing docketKey [2,0,10,7] 20 20 0,
   hearing docketKey [2,1,11,7] 20 20 0,
   hearing docketKey [2,1,10,8] 20 20 0,
   hearing docketKey [3,1,10,7] 20 20 0,
   hearing docketKey [3,0,10,7] 20 20 0,
   hearing docketKey [3,1,11,7] 20 20 0,
   hearing docketKey [3,1,10,8] 20 20 0,
   hearing docketKey [4,1,10,7] 20 20 0,
   hearing docketKey [4,0,10,7] 20 20 0,
   hearing docketKey [4,1,11,7] 20 20 0,
   hearing docketKey [4,1,10,8] 20 20 0,
   hearing docketKey [5,1,10,7] 20 20 0,
   hearing docketKey [5,0,10,7] 20 20 0,
   hearing docketKey [5,1,11,7] 20 20 0,
   hearing docketKey [5,1,10,8] 20 20 0]

open BookText
def scenario : Nat → Situation × Act
  | 0 => (.obscureDraft,.interpretForDrafter)
  | 1 => (.receivedPerformance,.demandSecurity)
  | 2 => (.pendingReturn,.pledge)
  | 3 => (.trafficSpike,.checkAccess)
  | 4 => (.unsuitableCrane,.warn)
  | _ => (.boilerQuestion,.inform)

def actual (ev : Input) : Outcomes :=
  let index := ev.history.2.getD 0 0
  let did := ev.history.2.getD 1 0
  let actor := ev.history.2.getD 2 0
  let deal := ev.history.2.getD 3 0
  let (s,a) := scenario index
  let e : BookText.Event Nat Nat := ⟨actor,deal,BookText.phase s,a⟩
  let ok := keeps (fun x => on did && decide (x=e)) (BookText.task 10 7 s)
  let stage := match BookText.phase s with | .formation => 0 | .performance => 1 | .afterEnd => 2
  one [bit ok,if ok then 0 else 10,stage]

def separate (ev : Input) : Outcomes :=
  let index := ev.history.2.getD 0 0
  let did := ev.history.2.getD 1 0
  let actor := ev.history.2.getD 2 0
  let deal := ev.history.2.getD 3 0
  let absent := did == 0 || actor != 10 || deal != 7
  let fail := if index < 3 then !absent else absent
  one [bit (!fail),10*bit fail,if index == 2 then 2 else bit (index != 0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [ok,liable,stage] =>
    10*ok+liable == 10 && stage ≤ 2
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,10,0]],[[1,0,0]],[[1,0,0]],[[1,0,0]],[[0,10,1]],[[1,0,1]],[[1,0,1]],[[1,0,1]],[[0,10,2]],[[1,0,2]],[[1,0,2]],[[1,0,2]],[[1,0,1]],[[0,10,1]],[[0,10,1]],[[0,10,1]],[[1,0,1]],[[0,10,1]],[[0,10,1]],[[0,10,1]],[[1,0,1]],[[0,10,1]],[[0,10,1]],[[0,10,1]]] := by
  rw [trial.replay checked]
  rfl

theorem normal (s : Situation) : Content.Respected policy (task 10 7 s) :=
  all_six _ _ s
end P003

end Obligations.Audit.Trial272.Conduct
