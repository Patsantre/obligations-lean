import Audit.Trial272.Kernel
import Audit.BookPriorityBranches
import Audit.BookPriorityLedger
import Audit.BookPrioritySearch
import Obligations.Accord

namespace Obligations.Audit.Trial272.Priority
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookPriority

def activeGeneral (g : Ground) (special incompatible : Bool) : Bool :=
  let status := fun l : Level =>
    if l = .obligations then (if incompatible then Status.excluded else .applicable)
    else if special then .applicable else .absent
  decide (search status (route (source g)) = .chosen .obligations)

theorem generalAG (s n : Bool) :
    activeGeneral .enrichment s n = true ↔ ¬s = true ∧ ¬n = true := by
  cases s <;> cases n <;> decide

namespace P004
/- 1.2/1 · 21:24 · Obligations.Audit.BookPriority.chosen_exact
Поставка партии 7 от 10 к 20, поиск срока доставки
Сарбаш, последовательность уровней для поставки. Сроки в примере условны.
Правило поставки даёт день 5, продажи день 8, общее договорное день 12. Статус поставки 0 отсутствует, 1 применимо, 2 исключение, 3 пробел сведений. Код 0 для срока и нарушения обозначает отсутствие вывода, если источник 4 или 5.
Поля фактов · spec:статус поставки;sale:есть правило продажи;delivered:день доставки
Поля ведомости · level:1 поставка 2 продажа 3 договор 4 исключение 5 пробел;due:срок;late:опоздание
Смена применимого уровня меняет срок и просрочку. Более общее правило бессильно при применимом специальном. Неизвестность и исключение останавливают поиск с разными причинами.
Извне дана квалификация каждого уровня для конкретного вопроса. День доставки известен к срезу. -/
def docketKey : String := "Поставка партии 7 от 10 к 20, поиск срока доставки"

def inputs : List Input :=
  [hearing docketKey [1,1,7] 20 20 0,
   hearing docketKey [0,1,7] 20 20 0,
   hearing docketKey [0,0,7] 20 20 0,
   hearing docketKey [3,1,7] 20 20 0,
   hearing docketKey [2,1,7] 20 20 0,
   hearing docketKey [0,1,9] 20 20 0,
   hearing docketKey [1,0,7] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let sale := ev.history.2.getD 1 0
  let delivered := ev.history.2.getD 2 0
  let r := search (fun l => match l with
    | .supply => match spec with | 0 => .absent | 1 => .applicable | 2 => .excluded | _ => .unknown
    | .sale => if on sale then .applicable else .absent
    | _ => .applicable) (route .supply)
  match r with
  | .chosen .supply => one [1,5,delivered-5]
  | .chosen .sale => one [2,8,delivered-8]
  | .chosen _ => one [3,12,delivered-12]
  | .excluded _ => one [4,0,0]
  | _ => one [5,0,0]

def separate (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let sale := ev.history.2.getD 1 0
  let delivered := ev.history.2.getD 2 0
  let n := if spec == 0 then 3-sale else if spec == 1 then 1 else spec+2
  let day := if n == 1 then 5 else if n == 2 then 8 else if n == 3 then 12 else 0
  one [n,day,if day == 0 then 0 else delivered-day]

def balance (ev : Input) (sheet : Record) : Bool :=
  let delivered := ev.history.2.getD 2 0
  match sheet with
  | [level,due,late] =>
    if level > 3 then due + late == 0 else due > 0 && due + late == max delivered due
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,5,2]],[[2,8,0]],[[3,12,0]],[[5,0,0]],[[4,0,0]],[[2,8,1]],[[1,5,2]]] := by
  rw [trial.replay checked]
  rfl
end P004

namespace P005
/- 1.2/2 · 22:26 · Obligations.Audit.BookPriority.scope311
Возврат делимого обогащения 100 лицом 10 потерпевшему 20
Сарбаш, гл. 1 § 2 вместе с гл. 2 § 5. Рассматривается возражение о неполноте.
Один вид и качество. При отсутствии исключения только обычай разрешает данную часть. Полное предложение относится к иному основанию принятия.
Поля фактов · spec:специальное регулирование;nature:препятствие по существу;amount:предложено;custom:обычай
Поля ведомости · scope:применима 311;refuse:можно отклонить;take:надо принять по 311;required:объём обязательного приёма по 311
Вытеснение общей нормы и полная передача оба исключают возражение по этому основанию, по разным причинам. Обычай меняет вывод внутри области.
Иные основания отказа вне дела. Объём приёма не равнозначен факту платежа. -/
def docketKey : String := "Возврат делимого обогащения 100 лицом 10 потерпевшему 20"

def inputs : List Input :=
  [hearing docketKey [0,0,40,0] 20 20 0,
   hearing docketKey [1,0,40,0] 20 20 0,
   hearing docketKey [0,1,40,0] 20 20 0,
   hearing docketKey [0,0,100,0] 20 20 0,
   hearing docketKey [0,0,40,1] 20 20 0,
   hearing docketKey [0,0,99,1] 20 20 0,
   hearing docketKey [1,0,40,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let nature := ev.history.2.getD 1 0
  let amount := ev.history.2.getD 2 0
  let custom := ev.history.2.getD 3 0
  let inside := activeGeneral .enrichment (on spec) (on nature)
  let part := inside && amount > 0 && amount < 100
  let accept := part && on custom
  one [bit inside,bit (part && !on custom),bit accept,if accept then amount else 0]

def separate (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let nature := ev.history.2.getD 1 0
  let amount := ev.history.2.getD 2 0
  let custom := ev.history.2.getD 3 0
  if spec+nature > 0 then one [0,0,0,0]
  else if amount == 100 || amount == 0 then one [1,0,0,0]
  else one [1,1-custom,custom,amount*custom]

def balance (ev : Input) (sheet : Record) : Bool :=
  let amount := ev.history.2.getD 2 0
  match sheet with
  | [scope,refuse,take,required] =>
    take + refuse ≤ scope && required == amount*take && (amount < 100 || required == 0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0,0]],[[0,0,0,0]],[[0,0,0,0]],[[1,0,0,0]],[[1,0,1,40]],[[1,0,1,99]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem selected (s n : Bool) (q : Nat) (f : PartialPerformance.Source → PartialPerformance.Offer → Prop) :
    let a : Consistency.Assessment PartialPerformanceConsistency.History Unit :=
      ⟨⟨⟨s=true,n=true,f⟩,⟨100,q⟩⟩,atDay 20,atDay 20,()⟩
    check311 a = .chosen .obligations ↔ activeGeneral .enrichment s n = true := by
  intro a
  rw [scope311,generalAG]
  rfl
end P005

namespace P006
/- 1.2/3 · 23:7 · Obligations.Audit.BookPriority.accord_joint
Заменить возврат 100 при реституции передачей вещи от 10 к 20
Сарбаш, пределы общих положений. Передача по соглашению с немедленным исполнением в связи с гл. 6 § 3.
Единственная замена, согласованная обеими сторонами и охватывающая весь возврат. Передача и подтверждение в день 6. При отсечении общего пути по иной норме результат реституции открыт.
Поля фактов · spec:специальное;nature:исключение по существу;other:ущерб третьему;publicHarm:общественный вред;receipt:получение
Поля ведомости · routeOK:допущено общее правило;ended:прекращено по нему;openAmt:сумма без подтверждённого прекращения
Согласованная вещь прекращает возврат по общему правилу только при разрешённом пути и получении. Одно соглашение недостаточно.
При исключении пути 100 обозначает объём без вывода о прекращении. Действие специальной нормы не рассчитано. -/
def docketKey : String := "Заменить возврат 100 при реституции передачей вещи от 10 к 20"

def inputs : List Input :=
  [hearing docketKey [0,0,0,0,1] 20 20 0,
   hearing docketKey [0,0,1,0,1] 20 20 0,
   hearing docketKey [0,0,0,1,1] 20 20 0,
   hearing docketKey [1,0,0,0,1] 20 20 0,
   hearing docketKey [0,1,0,0,1] 20 20 0,
   hearing docketKey [0,0,0,0,0] 20 20 0]

def allow (s n t p : Bool) := activeGeneral .restitution s n && !t && !p

def actual (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let nature := ev.history.2.getD 1 0
  let other := ev.history.2.getD 2 0
  let publicHarm := ev.history.2.getD 3 0
  let receipt := ev.history.2.getD 4 0
  let pass := allow (on spec) (on nature) (on other) (on publicHarm)
  let t := atDay 6
  let e := ClaimTransfer.Statutory.Evidence.decided true t
  let x : Accord.Transfer Nat Nat := ⟨10,20,77,t,e,e,if on receipt then some (t,e) else none,none,none,.pending⟩
  let performed := pass && (x.completion .onReceipt ev.knownThrough).isSome
  one [bit pass,bit performed,if performed then 0 else 100]

def separate (ev : Input) : Outcomes :=
  let spec := ev.history.2.getD 0 0
  let nature := ev.history.2.getD 1 0
  let other := ev.history.2.getD 2 0
  let publicHarm := ev.history.2.getD 3 0
  let receipt := ev.history.2.getD 4 0
  if spec+nature+other+publicHarm == 0 then one [1,receipt,100-100*receipt] else one [0,0,100]

def balance (ev : Input) (sheet : Record) : Bool :=
  let receipt := ev.history.2.getD 4 0
  match sheet with
  | [routeOK,ended,openAmt] =>
    ended ≤ routeOK && openAmt + ended*100 == 100 && ended ≤ receipt
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0]],[[0,0,100]],[[0,0,100]],[[0,0,100]],[[0,0,100]],[[1,0,100]]] := by
  rw [trial.replay checked]
  rfl

theorem exact_scope (s n t p : Bool) :
    accordSource (s=true) (n=true) (t=true) (p=true) = .chosen .obligations ↔ allow s n t p = true := by
  rw [accord_allowed]
  cases s <;> cases n <;> cases t <;> cases p <;> decide
end P006

end Obligations.Audit.Trial272.Priority
