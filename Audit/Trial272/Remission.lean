import Audit.Trial272.Kernel
import Audit.BookEarliestTests
import Audit.BookRepairRoute
import Audit.BookRepairTests

namespace Obligations.Audit.Trial272.Remission
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages

namespace P224
/- 5.6/§ · 275:10 · Obligations.Audit.BookRepair.gap
Два способа отнести возврат за ремонт
Сарбаш о расходах на заменяющее исполнение. Группировка статей и расчёт обеих трактовок являются реконструкцией.
Ремонт A в день 23 стоил 100, по причинам поведения кредитора признано 80. Дополнительные затраты и возврат по A на день 25. Код 0 нет привязки, 1 общая статья, 2 раздельные статьи.
Поля фактов · laterN:добавочный расход;refundN:возврат;routeN:документ об отнесении
Поля ведомости · pooled:вместе;targeted:раздельно;diffN:расхождение;due:возможный остаток
Возврат 100 даёт 30 или 50. Пока возврат не превысил 80 вывод о сумме одинаков. Неопределённость не означает двух несовместимых взысканий.
Доказано равенство для всех натуральных размеров при исходной паре 100 и 80. Единой обязательной трактовки автору не приписано. -/
def docketKey : String := "Два способа отнести возврат за ремонт"

def inputs : List Input :=
  [hearing docketKey [50,100,0] 25 25 0,
   hearing docketKey [50,80,0] 25 25 0,
   hearing docketKey [50,81,0] 25 25 0,
   hearing docketKey [50,100,1] 25 25 0,
   hearing docketKey [50,100,2] 25 25 0,
   hearing docketKey [0,100,0] 25 25 0,
   hearing docketKey [10,100,0] 25 25 0,
   hearing docketKey [50,70,0] 25 25 0,
   hearing docketKey [50,101,1] 25 25 0,
   hearing docketKey [50,101,0] 25 25 0,
   hearing docketKey [50,130,1] 25 25 0,
   hearing docketKey [50,150,1] 25 25 0,
   hearing docketKey [50,150,2] 25 25 0,
   hearing docketKey [50,151,1] 25 25 0]

def actual (ev : Input) : Outcomes :=
  let laterN := ev.history.2.getD 0 0
  let refundN := ev.history.2.getD 1 0
  let routeN := ev.history.2.getD 2 0
  let grant := if routeN==0 then none else some (routeN==2)
  match BookRepair.run 100 80 laterN refundN true,BookRepair.run 100 80 laterN refundN false with
  | .ok a,.ok b =>
    let row := fun x => [a,b,b-a,x]
    match BookRepair.resolve 100 80 laterN refundN grant with
    | some n => one (row n)
    | none => [row a,row b]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let laterN := ev.history.2.getD 0 0
  let refundN := ev.history.2.getD 1 0
  let routeN := ev.history.2.getD 2 0
  let a := 80+laterN-refundN
  let gap := min laterN (refundN-80)
  let x := [a,a+gap,gap,a]
  let y := [a,a+gap,gap,a+gap]
  if gap==0 || routeN==1 then one x else if routeN==2 then one y else [x,y]

def balance (ev : Input) (sheet : Record) : Bool :=
  let laterN := ev.history.2.getD 0 0
  match sheet with
  | [pooled,targeted,diffN,due] =>
    pooled+diffN==targeted && diffN≤laterN && (due==pooled || due==targeted)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,50,20,30],[30,50,20,50]],[[50,50,0,50]],[[49,50,1,49],[49,50,1,50]],[[30,50,20,30]],[[30,50,20,50]],[[0,0,0,0]],[[0,10,10,0],[0,10,10,10]],[[60,60,0,60]],[[29,50,21,29]],[[29,50,21,29],[29,50,21,50]],[[0,50,50,0]],[[0,50,50,0]],[[0,50,50,50]],[[0,50,50,0]]] := by
  rw [trial.replay checked]
  rfl

theorem agree (n r : Nat) : BookRepair.run 100 80 n r true = BookRepair.run 100 80 n r false ↔ r≤80 ∨ n=0 :=
  BookRepair.consistent n r
end P224

namespace P225
/- 5.7/§ · 277:3 · Obligations.Audit.BookEarliest.exact
Конкуренция приобретателей станка при неточных датах
Сарбаш о старшинстве. Множество допустимых первых дат из интервальной реконструкции. Преимущество по подаче иска не исследуется.
Станок 81 не передан. Участник 6 имеет действительное притязание с дня 4…6. Участник 7 с указанным интервалом. Сравниваются только живые притязания на ту же вещь.
Поля фактов · lo:не ранее;hi:не позднее;item:вещь по второму договору
Поля ведомости · a:может быть первым 6;b:может быть первым 7;holder:кто имеет определённое преимущество;gapN:приоритет открыт
При касании интервалов в 6 возможны оба первых. При завершении второго интервала 3 предпочтителен 7, если речь о том же станке.
Одновременность не разрешена произвольным порядком списка. Окончательное присуждение вещи здесь не выведено. -/
def docketKey : String := "Конкуренция приобретателей станка при неточных датах"

def inputs : List Input :=
  [hearing docketKey [7,8,81] 10 10 0,
   hearing docketKey [6,8,81] 10 10 0,
   hearing docketKey [3,8,81] 10 10 0,
   hearing docketKey [3,3,81] 10 10 0,
   hearing docketKey [3,4,81] 10 10 0,
   hearing docketKey [3,3,82] 10 10 0,
   hearing docketKey [4,4,81] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let lo := ev.history.2.getD 0 0
  let hi := ev.history.2.getD 1 0
  let item := ev.history.2.getD 2 0
  let live := ([6,7] : List Nat).filter fun p => p==6 || item==81
  let a := fun p : Nat => atDay (if p==6 then 4 else lo)
  let b := fun p : Nat => atDay (if p==6 then 6 else hi)
  let rows := IndividualDelivery.creationCandidates live a b
  let priority := fun p => IndividualDelivery.creationPriority rows id p none
  let first := match priority 6,priority 7 with | .preferred _,_ => 6 | _,.preferred _ => 7 | _,_ => 0
  one [bit (rows.contains 6),bit (rows.contains 7),first,bit (first==0)]

def separate (ev : Input) : Outcomes :=
  let lo := ev.history.2.getD 0 0
  let hi := ev.history.2.getD 1 0
  let item := ev.history.2.getD 2 0
  if item != 81 || lo>6 then one [1,0,6,0] else if hi<4 then one [0,1,7,0] else one [1,1,0,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [a,b,holder,gapN] =>
    a+b==1+gapN && holder==6*(1-b)+7*(1-a) && (gapN==1)==(holder==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,6,0]],[[1,1,0,1]],[[1,1,0,1]],[[0,1,7,0]],[[1,1,0,1]],[[1,0,6,0]],[[1,1,0,1]]] := by
  rw [trial.replay checked]
  rfl

open BookEarliest in
theorem candidates (xs : List Nat) (l h : Nat → Surety.Moment) (p : Nat)
    (ok : ∀ i ∈ xs, le (l i) (h i)) :
    p ∈ IndividualDelivery.creationCandidates xs l h ↔ ∃ v, valid xs l h v ∧ first xs v p :=
  BookEarliest.exact xs l h p ok
end P225

end Obligations.Audit.Trial272.Remission
