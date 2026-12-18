import Audit.Trial272.Kernel
import Audit.BookGuarantorTests
import Audit.BookSubrogationPlea
import Audit.BookSubrogationTests

namespace Obligations.Audit.Trial272.Plea
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Surety BookGuarantor

namespace P103
/- 3.9/1 · 147:36 · Obligations.Audit.BookSubrogation.survives
Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Признание и отказ по долгу 7 против давности
Сарбаш. Возражение об истекшей давности заявляет сам поручитель.
70 просрочены. Давность истекла. Позиция 0 молчание, 1 признание долга, 2 отказ от возражений. Никаких новых платежей или соглашений о сроке.
Поля фактов · stance:позиция должника;plea:заявил поручитель
Поля ведомости · bar:препятствие;collect:с поручителя;exposed:не взыскано
Все три позиции должника сохраняют защиту, но отсутствие заявления самого поручителя открывает взыскание 70.
Эффект признания для хода самой давности не выводится. В этом процессе она истекла по условию. -/
def docketKey : String := "Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Признание и отказ по долгу 7 против давности"

def inputs : List Input :=
  [hearing docketKey [1,1] 20 20 0,
   hearing docketKey [1,0] 20 20 0,
   hearing docketKey [2,1] 20 20 0,
   hearing docketKey [0,1] 20 20 0,
   hearing docketKey [2,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let stance := ev.history.2.getD 0 0
  let plea := ev.history.2.getD 1 0
  let h : Hearing Nat Nat := {secured := 7, underlyingLimitation := if on plea then .expiryPleadedBySurety else .expiredWithoutPlea, debtorPosition := match stance with | 1 => .admittedDebt | 2 => .waivedObjections | _ => .silent}
  match general.amount 20 [oldDebt] [] none (some h) with
  | .error _ => []
  | .ok n => one [bit h.barsSuit,n,70-n]

def separate (ev : Input) : Outcomes :=
  let plea := ev.history.2.getD 1 0
  one [plea,70*(1-plea),70*plea]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [bar,collect,exposed] =>
    collect+exposed==70 && (bar==0 || collect==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,70]],[[0,70,0]],[[1,0,70]],[[1,0,70]],[[0,70,0]]] := by
  rw [trial.replay checked]
  rfl
end P103

namespace P104
/- 3.9/2 · 149:5 · Obligations.Audit.BookSubrogation.can_refuse
Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Одно встречное требование к 1 на два долга
Реконструкция возможного распределения из BookSubrogation.shared. Единоличного выбора кредитора из неё не следует.
Долги 7 и 8 однородны, требования созрели. Можно использовать весь доступный зачёт в сумме не более совокупного долга. Единицы целые.
Поля фактов · a:долг 7;b:долг 8;budget:встречное
Поля ведомости · x:остаток 7;y:остаток 8;used:всего зачтено
Общий расход ограничен. Остаток первого долга варьирует между a−budget и минимумом a и общего остатка. При полном покрытии избыток ничего не меняет.
Минимальный конфликт двойного использования при 1, 1 и 1. Различные совместные пары не противоречат друг другу. Декларация о зачёте не предполагается. -/
def docketKey : String := "Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Одно встречное требование к 1 на два долга"

def inputs : List Input :=
  [hearing docketKey [3,4,2] 20 20 0,
   hearing docketKey [3,4,0] 20 20 0,
   hearing docketKey [3,4,7] 20 20 0,
   hearing docketKey [3,4,8] 20 20 0,
   hearing docketKey [1,4,2] 20 20 0,
   hearing docketKey [1,1,2] 20 20 0,
   hearing docketKey [1,1,1] 20 20 0,
   hearing docketKey [0,1,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let budget := ev.history.2.getD 2 0
  let pool := min budget (a+b)
  (List.range (a+1)).filterMap fun x =>
    let u := a-x
    let v := pool-u
    if u≤pool && v≤b then some [x,b-v,u+v] else none

def separate (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let budget := ev.history.2.getD 2 0
  ((List.range (min a (a+b-budget) + 1)).drop (a-budget)).map fun x =>
    [x,a+b-budget-x,min (a+b) budget]

def balance (ev : Input) (sheet : Record) : Bool :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let budget := ev.history.2.getD 2 0
  match sheet with
  | [x,y,used] =>
    x ≤ a && y ≤ b && x+y+used==a+b && used≤budget
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,4,2],[2,3,2],[3,2,2]],[[3,4,0]],[[0,0,7]],[[0,0,7]],[[0,3,2],[1,2,2]],[[0,0,2]],[[0,1,1],[1,0,1]],[[0,0,1]]] := by
  rw [trial.replay checked]
  rfl

theorem feasible (a b q x y : Nat) : BookSubrogation.shared a b q x y ↔ x ≤ a ∧ y ≤ b ∧ x+y = a+b-q :=
  BookSubrogation.shared_iff ..
theorem minimal : ¬BookSubrogation.shared 1 1 1 0 0 := by
  rw [feasible]
  decide
theorem possibleRange (a b q x : Nat) : (∃ y, BookSubrogation.shared a b q x y) ↔ a-q ≤ x ∧ x ≤ min a (a+b-q) :=
  BookSubrogation.can_refuse ..
end P104

namespace P105
/- 3.9/3 · 149:42 · Obligations.Audit.BookSubrogation.heir_example
Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Платёж поручителя и наследственная масса
Сарбаш. Ограничение взыскания по перешедшему требованию к наследнику.
Принятая выплата от 2 поступила 1. Наследство принято лицом 4. Других предоставлений нет, более ранние расходы массы установлены.
Поля фактов · payment:выплатил 2;estate:стоимость;prior:расход массы
Поля ведомости · recourse:с 4 в пользу 2;risk:остаётся у 2;free:свободно
При выплате 50 и массе 40 собственный риск поручителя 10, прежний расход 15 увеличивает его до 25.
Между несколькими наследниками суммы здесь не распределяются. -/
def docketKey : String := "Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Платёж поручителя и наследственная масса"

def inputs : List Input :=
  [hearing docketKey [50,40,0] 20 20 0,
   hearing docketKey [50,50,0] 20 20 0,
   hearing docketKey [50,40,15] 20 20 0,
   hearing docketKey [50,40,40] 20 20 0,
   hearing docketKey [20,40,0] 20 20 0,
   hearing docketKey [0,40,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let payment := ev.history.2.getD 0 0
  let estate := ev.history.2.getD 1 0
  let prior := ev.history.2.getD 2 0
  let h := Heir.mk 4 estate prior
  match h.claim 2 payment with
  | some ⟨4,2,.perform n⟩ => one [n,payment-n,estate-prior-n]
  | none => one [0,payment,estate-prior]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let payment := ev.history.2.getD 0 0
  let estate := ev.history.2.getD 1 0
  let prior := ev.history.2.getD 2 0
  let loss := payment+prior-estate
  one [payment-loss,loss,estate-prior-payment]

def balance (ev : Input) (sheet : Record) : Bool :=
  let payment := ev.history.2.getD 0 0
  let estate := ev.history.2.getD 1 0
  let prior := ev.history.2.getD 2 0
  match sheet with
  | [recourse,risk,free] =>
    recourse+risk==payment && free+prior+recourse==estate
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[40,10,0]],[[50,0,0]],[[25,25,0]],[[0,50,0]],[[20,0,20]],[[0,0,40]]] := by
  rw [trial.replay checked]
  rfl
end P105

namespace P106
/- 3.9/4 · 151:18 · Obligations.Audit.BookSubrogation.priority_example
Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Залог после частичного исполнения за должника
Сарбаш, исходный приоритет кредитора. Вариант с соглашением выделен как поздняя практика в модели Surety.Priority.agreed.
Остаток первоначального кредитора 5, поручитель уже выплатил 5. Чистая выручка общая. Режим 1 исполняет соглашение о доле поручителя. Несовместимую с остатками долю помечаем ошибкой.
Поля фактов · proceeds:выручка;terms:поручителю по договору;mode:соглашение
Поля ведомости · valid:допустимо;senior:кредитору;junior:поручителю;balanceA:остаток кредитора;balanceB:остаток поручителя;surplus:избыток
При выручке 6 распределение 5 и 1. По отдельному соглашению возможно 3 и 3. Условие о 1 даёт те же суммы, что приоритет 1.
Превышение остатка при распределении является ошибкой данных соглашения. Остатки за вычетом иных старших требований. -/
def docketKey : String := "Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Залог после частичного исполнения за должника"

def inputs : List Input :=
  [hearing docketKey [6,3] 20 20 0,
   hearing docketKey [5,3] 20 20 0,
   hearing docketKey [12,3] 20 20 0,
   hearing docketKey [6,3] 20 20 1,
   hearing docketKey [6,0] 20 20 1,
   hearing docketKey [6,6] 20 20 1,
   hearing docketKey [6,1] 20 20 1]

def actual (ev : Input) : Outcomes :=
  let proceeds := ev.history.2.getD 0 0
  let terms := ev.history.2.getD 1 0
  let mode := ev.reading
  let p : Surety.Priority := if on mode then .agreed terms else .originalFirst
  match (Balances.mk 5 5).distribute proceeds p with
  | .ok z => one [1,z.toCreditor,z.toSurety,z.remaining.originalCreditor,z.remaining.surety,z.surplus]
  | .error .invalidAllocation => one [0,0,0,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let proceeds := ev.history.2.getD 0 0
  let terms := ev.history.2.getD 1 0
  let mode := ev.reading
  let x := min 5 proceeds
  let y := if mode==0 then min 5 (proceeds-x) else terms
  if y>x || y<min 5 (proceeds-5) then one [0,0,0,0,0,0] else
  let first := min (proceeds-y) 5
  one [1,first,y,5-first,5-y,proceeds-10]

def balance (ev : Input) (sheet : Record) : Bool :=
  let proceeds := ev.history.2.getD 0 0
  let mode := ev.reading
  match sheet with
  | [valid,senior,junior,balanceA,balanceB,surplus] =>
    valid==0 || (senior+junior+surplus==proceeds && senior+balanceA==5 && junior+balanceB==5 && (mode !=0 || junior==0 || balanceA==0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,5,1,0,4,0]],[[1,5,0,0,5,0]],[[1,5,5,0,0,2]],[[1,3,3,2,2,0]],[[0,0,0,0,0,0]],[[0,0,0,0,0,0]],[[1,5,1,0,4,0]]] := by
  rw [trial.replay checked]
  rfl
end P106

namespace P107
/- 3.9/5 · 152:29 · Obligations.Audit.BookSubrogation.survives
Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Запрет возражений 2 в договоре о долге 7
Сарбаш. Запрет не устраняет защиту поручителя при встречном неисполнении.
Из цены 70 есть часть без предоставления. Должник признал долг или отказался от возражений. Проверяется размер взыскания при заявленной защите, а также судьба оговорки.
Поля фактов · ban:текст запрета;missing:объём без встречного;waived:отказ вместо признания
Поля ведомости · voidBan:ничтожная оговорка;award:взыскание;held:удержано
Текст оговорки меняет необходимость констатировать её ничтожность. Защищённая часть во всех случаях уменьшает взыскание на свой объём.
Размер непредоставленного встречного исполнения здесь установлен заранее. Причины и отказ от договора проверяются отдельно. -/
def docketKey : String := "Основной долг 7 должника 0 перед кредитором 1 обеспечен поручительством 100 лица 2. В наследственном деле должника замещает лицо 4 · Запрет возражений 2 в договоре о долге 7"

def inputs : List Input :=
  [hearing docketKey [1,30,1] 20 20 0,
   hearing docketKey [0,30,1] 20 20 0,
   hearing docketKey [1,0,1] 20 20 0,
   hearing docketKey [1,70,1] 20 20 0,
   hearing docketKey [1,30,0] 20 20 0,
   hearing docketKey [0,30,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let ban := ev.history.2.getD 0 0
  let missing := ev.history.2.getD 1 0
  let waived := ev.history.2.getD 2 0
  let h : Hearing Nat Nat := {secured := 7, suspendedPrice := missing, contractualBan := on ban, debtorPosition := if on waived then .waivedObjections else .admittedDebt}
  match general.amount 20 [oldDebt] [] none (some h) with
  | .ok n => one [bit h.banIsVoid,n,70-n]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let ban := ev.history.2.getD 0 0
  let missing := ev.history.2.getD 1 0
  one [ban,70-missing,missing]

def balance (ev : Input) (sheet : Record) : Bool :=
  let ban := ev.history.2.getD 0 0
  let missing := ev.history.2.getD 1 0
  match sheet with
  | [voidBan,award,held] =>
    held+award==70 && held==missing && voidBan==ban
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,40,30]],[[0,40,30]],[[1,70,0]],[[1,0,70]],[[1,40,30]],[[0,40,30]]] := by
  rw [trial.replay checked]
  rfl
end P107

end Obligations.Audit.Trial272.Plea
