import Audit.Trial272.Kernel
import Audit.BookPriorityClaimDistribution
import Audit.BookPriorityClaimRoutes
import Audit.BookPriorityClaimTests

namespace Obligations.Audit.Trial272.Claimants
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PluralObligation SolidaryCreditors BookPriorityClaim
def group2 : Parties Nat 2 :=
  ⟨by decide,fun i => 20+i.val,by intro i j h; exact Fin.ext (Nat.add_left_cancel h),10,by intro i; change 20+i.val ≠ 10; omega⟩
def direct (r : Direction 2) : Record :=
  let ok := fun i => (checkRecipient group2 r i (group2.member i) .authorized).toOption.isSome
  [bit (r == .free),bit (ok 0),bit (ok 1),bit (r == .competing)]

namespace P066
/- 2.23/1 · 101:14 · Obligations.Audit.BookPriorityClaim.free_iff
Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Выбор адресата при одном, двух или нуле действующих требований
Сарбаш о свободе выбора до требования. 0 учитываются все действующие требования, 1 отдельная гипотеза приоритета первого.
Дни вручения, 0 означает недоставку. Платёж предлагается в день 10 после писем. При конкуренции модель не подтверждает единственного адресата.
Поля фактов · oneAt:от 20;twoAt:от 21;mode:трактовка
Поля ведомости · free:свободно;firstOK:можно 20;secondOK:можно 21;contested:конкуренция
До действующих требований оба доступны. Вручение одного сужает выбор. При совпадающих датах даже приоритет первого оставляет конкуренцию.
Модель не выбирает произвольного получателя при конкуренции. Преждевременное требование не возобновляется. -/
def docketKey : String := "Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Выбор адресата при одном, двух или нуле действующих требований"

def inputs : List Input :=
  [hearing docketKey [0,0] 10 20 0,
   hearing docketKey [5,0] 10 20 0,
   hearing docketKey [0,10] 10 20 0,
   hearing docketKey [5,10] 10 20 0,
   hearing docketKey [5,10] 10 20 1,
   hearing docketKey [10,10] 10 20 1,
   hearing docketKey [4,0] 10 20 0,
   hearing docketKey [11,0] 10 20 0]

def actual (ev : Input) : Outcomes :=
  let oneAt := ev.history.2.getD 0 0
  let twoAt := ev.history.2.getD 1 0
  let mode := ev.reading
  let sent := fun d => if on d then UnilateralExercise.Delivery.received d else .undelivered
  let ds : List (Demand 2) := [⟨0,sent oneAt,true⟩,⟨1,sent twoAt,true⟩]
  let r := if on mode then firstRoute dates ds ev.cut.day else direction dates ds ev.cut.day
  one (direct r)

def separate (ev : Input) : Outcomes :=
  let oneAt := ev.history.2.getD 0 0
  let twoAt := ev.history.2.getD 1 0
  let mode := ev.reading
  let x := 5 ≤ oneAt && oneAt ≤ 10
  let y := 5 ≤ twoAt && twoAt ≤ 10
  if !x && !y then one [1,1,1,0] else if x && y && (mode == 0 || oneAt == twoAt) then one [0,0,0,1]
  else if x && (!y || oneAt < twoAt) then one [0,1,0,0] else one [0,0,1,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [free,firstOK,secondOK,contested] =>
    firstOK * secondOK == free && contested == bit (firstOK+secondOK == 0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,1,0]],[[0,1,0,0]],[[0,0,1,0]],[[0,0,0,1]],[[0,1,0,0]],[[0,0,0,1]],[[1,1,1,0]],[[1,1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P066

namespace P067
/- 2.23/2 · 102:20 · Obligations.Audit.BookPriorityClaim.delay
Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Персональная отсрочка для 20 до дня 12
Сарбаш, личное возражение. Проверка своевременности в день предъявления следует из модели.
Первое письмо 20 в день 5, второе 21 в день 10. Дополнительное вручение 20 в день 12 при наличии. Коды отсрочки 1 действует до дня 12, 0 нет.
Поля фактов · delayA:отсрочка 20;delayB:отсрочка 21;again:новое письмо;cut:дата
Поля ведомости · free:свободно;firstOK:можно 20;secondOK:можно 21;contested:конкуренция
Письмо 21 действует при личной отсрочке 20. При двух отсрочках ранние письма и на день 12 не действуют. Повторное вручение меняет адресата.
Состояние свободы от указаний не означает наступления срока к каждому. Проверяется только связывающий эффект заявлений. -/
def docketKey : String := "Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Персональная отсрочка для 20 до дня 12"

def inputs : List Input :=
  [hearing docketKey [1,0,0] 10 20 0,
   hearing docketKey [0,0,0] 10 20 0,
   hearing docketKey [1,1,0] 10 20 0,
   hearing docketKey [1,1,0] 12 20 0,
   hearing docketKey [1,1,1] 12 20 0,
   hearing docketKey [1,0,1] 12 20 0,
   hearing docketKey [1,0,0] 12 20 0,
   hearing docketKey [1,1,1] 11 20 0,
   hearing docketKey [1,0,0] 9 20 0]

def actual (ev : Input) : Outcomes :=
  let delayA := ev.history.2.getD 0 0
  let delayB := ev.history.2.getD 1 0
  let again := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let t : Terms 2 := ⟨5,fun i => if i == 0 then 12*delayA else 12*delayB⟩
  let ds := if on again then ⟨0,.received 12,true⟩ :: requests else requests
  one (direct (direction t ds cut))

def separate (ev : Input) : Outcomes :=
  let delayA := ev.history.2.getD 0 0
  let delayB := ev.history.2.getD 1 0
  let again := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let a := delayA == 0 || (again == 1 && cut ≥ 12)
  let b := delayB == 0 && cut ≥ 10
  one [bit (!a && !b),bit (!b),bit (!a),bit (a && b)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [free,firstOK,secondOK,contested] =>
    firstOK * secondOK == free && contested == bit (firstOK+secondOK == 0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,1,0]],[[0,0,0,1]],[[1,1,1,0]],[[1,1,1,0]],[[0,1,0,0]],[[0,0,0,1]],[[0,0,1,0]],[[1,1,1,0]],[[1,1,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P067

namespace P068
/- 2.23/3 · 103:18 · Obligations.Audit.BookPriorityClaim.release
Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · После частичной оплаты погасить остаток в пользу одного кредитора
Сарбаш, полное исполнение надлежащему солидарному кредитору.
Ранее зачтены 40 в пользу 20. В день 10 платёж лично одному из двух. При наличии письма 21 от дня 8 принимается только его направление. Суммы не выше фактического предоставления.
Поля фактов · toID:получатель;paid:новый платёж;message:вручено от 21
Поля ведомости · posted:применено;toA:общее к 20;toB:общее к 21;unallocated:не учтено;valid:надлежащий адресат
После выплаты остатка надлежащему кредитору оба теряют внешнее требование. Один недоплаченный рубль остаётся общим. Лишнее и не принятое в расчёт показаны отдельно.
Внутреннее распределение вынесено в 2.23/4. Полномочия представителя не нужны при личном получении. -/
def docketKey : String := "Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · После частичной оплаты погасить остаток в пользу одного кредитора"

def inputs : List Input :=
  [hearing docketKey [21,60,1] 10 10 0,
   hearing docketKey [21,59,1] 10 10 0,
   hearing docketKey [21,70,1] 10 10 0,
   hearing docketKey [20,60,1] 10 10 0,
   hearing docketKey [20,60,0] 10 10 0,
   hearing docketKey [21,60,0] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let toID := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let message := ev.history.2.getD 2 0
  let a : External 2 100 := (Account.start .solidaryCreditors).post 0 40
  let ds : List (Demand 2) := if on message then [⟨1,.received 8,true⟩] else []
  let who : Fin 2 := if toID == 20 then 0 else 1
  match receive a group2 dates ds ev.cut.day who toID .unauthorized paid with
  | .error _ => one [0,a.claimAmount 0,a.claimAmount 1,paid,0]
  | .ok z => one [z.receipt.credited,z.account.claimAmount 0,z.account.claimAmount 1,z.excess,1]

def separate (ev : Input) : Outcomes :=
  let toID := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let message := ev.history.2.getD 2 0
  let ok := bit (message == 0 || toID == 21)
  let u := min 60 paid * ok
  one [u,60-u,60-u,paid-u,ok]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [posted,toA,toB,unallocated,valid] =>
    posted+toA==60 && toA==toB && paid==unallocated+posted && (valid==1 || posted==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[60,0,0,0,1]],[[59,1,1,0,1]],[[60,0,0,10,1]],[[0,60,60,60,0]],[[60,0,0,0,1]],[[60,0,0,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P068

namespace P069
/- 2.23/4 · 103:41 · Obligations.Audit.BookPriorityClaim.transfers
Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Синдикат с получением всей суммы кредитором 21
Сарбаш, внутреннее перечисление по установленным долям. Числа проекта.
Отдельный состав с третьим кредитором 22. Доли 20, 21 и 22 соответственно 30, 50, 20. Получивший 21 удержал своё, затем перечисляет 10 кредитору 20 и ещё две заданные суммы. Внешний долг уже закрыт.
Поля фактов · a:ещё перечислено 20;b:перечислено 22
Поля ведомости · firstDue:остаток 20;self:остаток 21;thirdDue:остаток 22;totalAmt:всего перечислить;excess:вне зачтённого
Раздельный учёт сохраняет общий остаток. Лишнее для 20 не гасит долг перед 22. Получатель всей суммы не получает требования против самого себя.
Порядок возврата избыточного платежа отдельно не устанавливается. -/
def docketKey : String := "Должник 10. Претенденты 20 и 21, общий долг 7 на 100, общий срок 5. Номера кредиторов 0 и 1. Допустимый адресат определяется до передачи · Синдикат с получением всей суммы кредитором 21"

def inputs : List Input :=
  [hearing docketKey [20,20] 20 20 0,
   hearing docketKey [19,20] 20 20 0,
   hearing docketKey [20,0] 20 20 0,
   hearing docketKey [20,21] 20 20 0,
   hearing docketKey [0,20] 20 20 0,
   hearing docketKey [0,0] 20 20 0,
   hearing docketKey [25,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let s := distribute (⟨1,100⟩ : Receipt 3) syndicate
  let l := (ledger s [(0,10),(2,b),(0,a)]).book
  one [l.claimAmount 0,l.claimAmount 1,l.claimAmount 2,l.remaining,10+a+b-(50-l.remaining)]

def separate (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let x := 20-a
  let y := 20-b
  one [x,0,y,x+y,(a-20)+(b-20)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  match sheet with
  | [firstDue,self,thirdDue,totalAmt,excess] =>
    firstDue+thirdDue==totalAmt && self==0 && totalAmt+10+a+b==50+excess
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,0,0]],[[1,0,0,1,0]],[[0,0,20,20,0]],[[0,0,0,0,1]],[[20,0,0,20,0]],[[20,0,20,40,0]],[[0,0,20,20,5]]] := by
  rw [trial.replay checked]
  rfl
end P069

end Obligations.Audit.Trial272.Claimants
