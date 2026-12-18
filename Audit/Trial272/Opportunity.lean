import Audit.Trial272.Kernel
import Audit.BookPointLossPrice
import Audit.Trial272.WorkLoss
import Obligations.DamageValuation

namespace Obligations.Audit.Trial272.Opportunity
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages WorkLoss

namespace P207
/- 5.1/4 · 256:16 · Obligations.Damages.costsSavedReduceLoss
Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Разница финансовых результатов
Сарбаш о расходах при оценке выгоды. Оба денежных потока заданы раздельно.
Подтверждена причинная связь. Договор принёс бы 100. Доход нарушителя и другие убытки в этом опыте отсутствуют.
Поля фактов · saved:плановые издержки;rev:выручка по факту;cost:издержки по факту;chance:источник дохода доказан
Поля ведомости · profit:выгода;due:доплатить;claim:есть обязанность
При исчезновении дохода 100 и экономии 30 размер составляет 70. Фактический убыток 10 увеличивает разницу до 80.
Не допускается вторичное предъявление тех же фактических издержек как отдельного реального ущерба. -/
def docketKey : String := "Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Разница финансовых результатов"

def inputs : List Input :=
  [hearing docketKey [30,0,0,1] 6 6 0,
   hearing docketKey [100,0,0,1] 6 6 0,
   hearing docketKey [30,50,0,1] 6 6 0,
   hearing docketKey [30,50,10,1] 6 6 0,
   hearing docketKey [30,0,10,1] 6 6 0,
   hearing docketKey [30,0,0,0] 6 6 0,
   hearing docketKey [30,80,0,1] 6 6 0]

def actual (ev : Input) : Outcomes :=
  let saved := ev.history.2.getD 0 0
  let rev := ev.history.2.getD 1 0
  let cost := ev.history.2.getD 2 0
  let chance := ev.history.2.getD 3 0
  let t := Trading.mk 100 saved rev cost
  let f := lossBook [⟨8,atDay 4,proved,.profit (.decided (on chance) (atDay 5)) t⟩]
  match result f ev.knownThrough with
  | .ok z => one [z.profit,z.damages,bit z.damagesDuty.isSome]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let saved := ev.history.2.getD 0 0
  let rev := ev.history.2.getD 1 0
  let cost := ev.history.2.getD 2 0
  let chance := ev.history.2.getD 3 0
  let net : Int := (100 - Int.ofNat saved) - (Int.ofNat rev - Int.ofNat cost)
  let n := chance * net.toNat
  one [n,n,bit (n>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let cost := ev.history.2.getD 2 0
  let chance := ev.history.2.getD 3 0
  match sheet with
  | [profit,due,claim] =>
    due==profit && (due>0)==(claim==1) && due≤100+cost && (due==0 || chance==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[70,70,1]],[[0,0,0]],[[20,20,1]],[[30,30,1]],[[80,80,1]],[[0,0,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem noTrade (revenue saved : Nat) : (Trading.mk revenue saved 0 0).shortfall = revenue - saved :=
  costsSavedReduceLoss revenue saved
end P207

namespace P208
/- 5.1/5 · 257:6 · Obligations.Damages.provedLossNeedsValuation
Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Установленный факт потери без суммы
Сарбаш о необходимости оценки. Программа отличает отсутствие решения от нулевой оценки.
Возможный ущерб по статье 7. Причинность разрешена 5, оценка по наличию датирована 9. Денежных платежей не было.
Поля фактов · causeN:причинность;orderN:есть оценка;valueN:величина;seen:известно по
Поля ведомости · status:1 начислено 2 нужна оценка 3 негодная оценка 4 исключено;due:сумма;dutyN:обязанность
Для доказанной потери без суммы требуется оценка. Она не обнуляет право. При отрицательной причинности оценка не требуется.
Нулевая оценка кодируется отдельно как неприемлемая для уже установленной положительной потери. -/
def docketKey : String := "Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Установленный факт потери без суммы"

def inputs : List Input :=
  [hearing docketKey [1,0,40] 6 9 0,
   hearing docketKey [0,0,40] 6 9 0,
   hearing docketKey [1,1,40] 6 9 0,
   hearing docketKey [1,1,40] 6 8 0,
   hearing docketKey [1,1,0] 6 9 0,
   hearing docketKey [1,1,41] 6 9 0,
   hearing docketKey [0,1,40] 6 9 0]

def actual (ev : Input) : Outcomes :=
  let causeN := ev.history.2.getD 0 0
  let orderN := ev.history.2.getD 1 0
  let valueN := ev.history.2.getD 2 0
  let q := if on orderN then some (atDay 9,valueN) else none
  let f := lossBook [⟨7,atDay 4,.decided (on causeN) (atDay 5),.actual (.judicial q)⟩]
  match result f ev.knownThrough with
  | .ok z => one [if z.actual>0 then 1 else 4,z.damages,bit z.damagesDuty.isSome]
  | .error (.estimateRequired 7) => one [2,0,0]
  | .error (.invalidEstimate 7) => one [3,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let causeN := ev.history.2.getD 0 0
  let orderN := ev.history.2.getD 1 0
  let valueN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  if causeN==0 then one [4,0,0] else if orderN==0 || seen<9 then one [2,0,0]
  else if valueN==0 then one [3,0,0] else one [1,valueN,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let valueN := ev.history.2.getD 2 0
  match sheet with
  | [status,due,dutyN] =>
    (status==1)==(due>0) && (due>0)==(dutyN==1) && due≤valueN
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,0,0]],[[4,0,0]],[[1,40,1]],[[2,0,0]],[[3,0,0]],[[1,41,1]],[[4,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P208

namespace P209
/- 5.1/6 · 259:25 · Obligations.Audit.BookPointLoss.threat
Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Пресечение угрозы и уже совершённое действие
Сарбаш о запрете нарушающего действия. Отличаем пресечение угрозы от денежной ответственности.
Лицо 3 перед 4 обязано воздерживаться от действия 5 с дня 1. Эпизод 1 с 3 до 6, пресечение по природе обязательства возможно. Вариант с совершённым действием учитывается отдельно.
Поля фактов · who:участник;factN:1 действие 0 угроза;knownN:день установления;cut:срез;seen:известно по
Поля ведомости · ban:1 пресечь 2 выяснить;past:1 нарушение 2 выяснить;debtor:кому запрет;creditor:в пользу
На 6 основание для пресечения исчезает. Состоявшееся нарушение сохраняется в истории, а одной угрозы для него недостаточно.
Юридическая возможность пресечения задана, причинность и размер убытков не выводятся. -/
def docketKey : String := "Денежные опыты продолжают эпизод 3 из расчёта убытков, день 4. Дело с запретом касается отдельной обязанности 2 по договору 1. · Пресечение угрозы и уже совершённое действие"

def inputs : List Input :=
  [hearing docketKey [3,0,3] 3 8 0,
   hearing docketKey [3,0,3] 2 8 0,
   hearing docketKey [3,0,3] 6 8 0,
   hearing docketKey [3,0,3] 5 8 0,
   hearing docketKey [8,0,3] 3 8 0,
   hearing docketKey [3,1,3] 3 8 0,
   hearing docketKey [3,1,3] 6 8 0,
   hearing docketKey [3,0,7] 3 8 0,
   hearing docketKey [3,0,7] 3 5 0,
   hearing docketKey [3,0,5] 3 5 0,
   hearing docketKey [3,0,6] 3 5 0,
   hearing docketKey [3,1,7] 3 5 0,
   hearing docketKey [3,1,5] 3 5 0]

def actual (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let factN := ev.history.2.getD 1 0
  let knownN := ev.history.2.getD 2 0
  let row : Conduct Nat Nat Nat := ⟨1,who,5,atDay 3,some (atDay 6),.decided true (atDay knownN)⟩
  let r := {BookPointLoss.stop with acts := if on factN then [row] else [],threats := if on factN then [] else [row]}
  let y := match r.breach 1 ev.cut ev.knownThrough .liable with | .ok z => bit z.isSome | _ => 2
  match r.injunction ev.cut ev.knownThrough with
  | .ok (some v) => one [1,y,v.debtor,v.creditor]
  | .ok none => one [0,y,0,0]
  | .error (.factNeeded 2) => one [2,y,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let who := ev.history.2.getD 0 0
  let factN := ev.history.2.getD 1 0
  let knownN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let a := if who != 3 || cut<3 then 0 else if seen<knownN then 2 else 1
  let x := if cut<6 then a else 0
  one [x,a*factN,3*bit (x==1),4*bit (x==1)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let factN := ev.history.2.getD 1 0
  let cut := ev.cut.day
  match sheet with
  | [ban,past,debtor,creditor] =>
    (ban==1)==(debtor==3 && creditor==4) && (past==0 || factN==1) && (ban==0 || cut<6)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,3,4]],[[0,0,0,0]],[[0,0,0,0]],[[1,0,3,4]],[[0,0,0,0]],[[1,1,3,4]],[[0,1,0,0]],[[1,0,3,4]],[[2,0,0,0]],[[1,0,3,4]],[[2,0,0,0]],[[2,2,0,0]],[[1,1,3,4]]] := by
  rw [trial.replay checked]
  rfl
end P209

end Obligations.Audit.Trial272.Opportunity
