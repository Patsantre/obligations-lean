import Audit.Trial272.Kernel
import Audit.BookRemediesBinding
import Audit.BookRemediesGoods
import Audit.BookRemediesWork

namespace Obligations.Audit.Trial272.Election
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookRemedies ChoiceOfPerformance
def remedy : Nat → Goods
  | 1 => .reducePrice
  | 2 => .repairFree
  | 3 => .reimburseRepair
  | _ => .deliver
def goodsResponse (g : Option Goods) : Record :=
  match g with
  | none => [0,0,0]
  | some .deliver => [4,0,1]
  | some .repairFree => [2,0,1]
  | some .reducePrice => [1,15,0]
  | some .reimburseRepair => [3,22,0]
def statement (byBuyer g reached : Nat) : Notice Goods :=
  ⟨if on byBuyer then .creditor else .debtor, remedy g,on reached⟩

namespace P010
/- 1.4/1 · 29:10 · Obligations.Audit.BookRemedies.buyer_exact
Единственное заявление по партии 7
Сарбаш о выборе покупателя при недостатках товара.
Покупатель 20, продавец 10. Выбор 1 уменьшить цену на 15, 2 устранить дефект, 3 возместить расходы 22, 4 передать вещь. Величины установлены. Стадия 0 до передачи, 1 после поставки с дефектом.
Поля фактов · bad:стадия;buyer:говорит покупатель;item:предмет;sent:вручено
Поля ведомости · branch:средство;amount:денежное последствие;act:нужна вещь или работа
После передачи выбор связывает только при вручении заявления покупателя о доступном средстве. До передачи сохраняется исходный предмет.
Ноль означает отсутствие зафиксированного выбора, право выбора сохраняется. -/
def docketKey : String := "Единственное заявление по партии 7"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1] 20 20 0,
   hearing docketKey [0,1,1,1] 20 20 0,
   hearing docketKey [1,0,1,1] 20 20 0,
   hearing docketKey [1,1,1,0] 20 20 0,
   hearing docketKey [1,1,4,1] 20 20 0,
   hearing docketKey [1,1,2,1] 20 20 0,
   hearing docketKey [1,1,3,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let bad := ev.history.2.getD 0 0
  let buyer := ev.history.2.getD 1 0
  let item := ev.history.2.getD 2 0
  let sent := ev.history.2.getD 3 0
  let stage := if on bad then SaleStage.defective else .initial
  one (goodsResponse (required stage [statement buyer item sent]))

def separate (ev : Input) : Outcomes :=
  let bad := ev.history.2.getD 0 0
  let buyer := ev.history.2.getD 1 0
  let item := ev.history.2.getD 2 0
  let sent := ev.history.2.getD 3 0
  if bad == 0 then one [4,0,1] else if buyer * sent == 0 || item == 4 then one [0,0,0]
  else one [item,if item == 1 then 15 else if item == 3 then 22 else 0,bit (item==2)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [branch,amount,act] =>
    (amount == 0 || act == 0) && (branch != 0 || amount+act == 0) && branch ≤ 4
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,15,0]],[[4,0,1]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[2,0,1]],[[3,22,0]]] := by
  rw [trial.replay checked]
  rfl
end P010

namespace P011
/- 1.4/2 · 30:28 · Obligations.Audit.BookRemedies.first_exact
Два письма по той же дефектной партии 7
Сарбаш о связанности выбором. Порядок по поступлению в реконструкции.
Покупатель 20, продавец 10. Выбор 1 уменьшить цену на 15, 2 устранить дефект, 3 возместить расходы 22, 4 передать вещь. Величины установлены. Первое письмо в день 8, второе от покупателя о ремонте в день 9. Дефект установлен.
Поля фактов · msg:первое вручено;author:первый покупатель;firstItem:первый предмет;later:второе вручено
Поля ведомости · branch:средство;amount:денежное последствие;act:нужна вещь или работа
Своевременные 22 сохраняются при втором письме. Если первое не связывает, следует ремонт. Когда не доставлены оба, выбор открыт.
Время считается раздельным. Одновременные письма не рассмотрены. -/
def docketKey : String := "Два письма по той же дефектной партии 7"

def inputs : List Input :=
  [hearing docketKey [1,1,3,1] 20 20 0,
   hearing docketKey [0,1,3,1] 20 20 0,
   hearing docketKey [1,0,3,1] 20 20 0,
   hearing docketKey [1,1,4,1] 20 20 0,
   hearing docketKey [1,1,1,1] 20 20 0,
   hearing docketKey [1,1,3,0] 20 20 0,
   hearing docketKey [0,1,3,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let msg := ev.history.2.getD 0 0
  let author := ev.history.2.getD 1 0
  let firstItem := ev.history.2.getD 2 0
  let later := ev.history.2.getD 3 0
  let a := statement author firstItem msg
  let b := statement 1 2 later
  one (goodsResponse (first remedies [a,b]))

def separate (ev : Input) : Outcomes :=
  let msg := ev.history.2.getD 0 0
  let author := ev.history.2.getD 1 0
  let firstItem := ev.history.2.getD 2 0
  let later := ev.history.2.getD 3 0
  let binds := msg * author == 1 && firstItem != 4
  if binds then one [firstItem,if firstItem == 3 then 22 else 15,0]
  else one [2*later,0,later]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [branch,amount,act] =>
    (amount == 0 || act == 0) && (branch != 0 || amount+act == 0) && branch ≤ 4
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,22,0]],[[2,0,1]],[[2,0,1]],[[2,0,1]],[[1,15,0]],[[3,22,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P011

namespace P012
/- 1.5/§ · 31:10 · Obligations.Audit.BookRemedies.never_compel
Исправление недостатка работы 7 или её повторное выполнение
Сарбаш о возможности подрядчика заменить исправление и пределе прав заказчика.
Заказчик требует исправления. Альтернативный запрос о понуждении к повторной работе проверяется отдельно от предложения подрядчика. Убыток 30, выплата 8 учитывается по пути замены.
Поля фактов · redo:заявлена повторная работа;actor:предлагает подрядчик;good:надлежащее;item:предложена замена
Поля ведомости · force:можно требовать заявленное;take:обязателен приём;loss:остаток по замене;credit:учтено
Право предложить повторное выполнение не даёт заказчику права его требовать. При надлежащем предложении надо принять, остаток убытка 22.
Отсутствие обязанности принять замену не разрешает вопрос об иных убытках. -/
def docketKey : String := "Исправление недостатка работы 7 или её повторное выполнение"

def inputs : List Input :=
  [hearing docketKey [1,1,1,1] 20 20 0,
   hearing docketKey [0,1,1,1] 20 20 0,
   hearing docketKey [1,0,1,1] 20 20 0,
   hearing docketKey [1,1,0,1] 20 20 0,
   hearing docketKey [1,1,1,0] 20 20 0,
   hearing docketKey [0,1,0,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let redo := ev.history.2.getD 0 0
  let actor := ev.history.2.getD 1 0
  let good := ev.history.2.getD 2 0
  let item := ev.history.2.getD 3 0
  let f : File := ⟨true,if on actor then .debtor else .creditor,if on item then .perform .redo else .perform .correct,on good,30,8⟩
  let q : Content Work := if on redo then .perform .redo else .perform .correct
  let a := account f
  one [bit (f.claimForCorrection && q == terms.main),bit a.accept,a.lossDue.getD 0,a.credited]

def separate (ev : Input) : Outcomes :=
  let redo := ev.history.2.getD 0 0
  let actor := ev.history.2.getD 1 0
  let good := ev.history.2.getD 2 0
  let item := ev.history.2.getD 3 0
  let yes := actor*good*item
  one [1-redo,yes,22*yes,8*yes]

def balance (ev : Input) (sheet : Record) : Bool :=
  let redo := ev.history.2.getD 0 0
  match sheet with
  | [force,take,loss,credit] =>
    force + redo == 1 && credit+loss == 30*take
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,22,8]],[[1,1,22,8]],[[0,0,0,0]],[[0,0,0,0]],[[0,0,0,0]],[[1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem noRedo (f : File) : ¬ demand f (.perform .redo) := never_compel f
end P012

end Obligations.Audit.Trial272.Election
