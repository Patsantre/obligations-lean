import Audit.Trial272.Kernel
import Audit.BookForceTests
import Audit.BookPointLossFault
import Audit.Trial272.Ceilings
import Obligations.Responsibility

namespace Obligations.Audit.Trial272.Fault
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages WorkLoss
def fact (n day : Nat) : ClaimTransfer.Statutory.Evidence :=
  if n==2 then .pending else .decided (on n) (atDay day)
def record (a b biz : Nat) (endDay : Nat) : Responsibility.Case Nat Nat :=
  {ref := lossRef,closed := some (atDay endDay),factsAt := fun _ => {wrongful := fact 1 4,inBusiness := fact biz 4,care := ⟨fact a 4,fact b 4⟩}}
def expense := lossBook [⟨7,atDay 4,fact 1 4,.actual (.established 90 (atDay 4))⟩]
def findings (c : Responsibility.Case Nat Nat) (u : Surety.Moment) :=
  let r := c.decide lossRef.occurred u
  let t := match r with
    | .noFault => 1 | .culpable => 2 | .pending => 3 | .faultNotRebutted => 4
    | .businessRisk => 5 | .forceMajeure => 6 | .conflicting => 7 | _ => 0
  match c.award expense (some lossRef) (atDay 4) u (fun _ n => n) with
  | .ok z => one [t,z.damages,bit z.damagesDuty.isSome]
  | .error .liabilityEvidence => one [t,0,2]
  | _ => []

namespace P232
/- 5.10/1 · 286:7 · Obligations.Audit.BookPointLoss.care
Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Две оценки должной заботливости
Сарбаш об осмотрительности и принятии всех мер. Модель принимает раздельные оценки фактов.
Обычная ответственность по вине, исследование доказательств ещё не окончено на 5. Нет события непреодолимой силы.
Поля фактов · a:должная заботливость;b:все меры
Поля ведомости · kindN:1 нет вины 2 виновен 3 пробел;money:убытки;dutyN:1 взыскать 2 открыто
Один доказанный отрицательный признак исключает положительную оценку. Один положительный при неизвестном втором не решает вопрос.
Три значения каждого признака проверены во всех девяти сочетаниях. Это не алгоритм оценки первичных документов. -/
def docketKey : String := "Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Две оценки должной заботливости"

def inputs : List Input :=
  [hearing docketKey [1,1] 4 5 0,
   hearing docketKey [1,0] 4 5 0,
   hearing docketKey [0,1] 4 5 0,
   hearing docketKey [1,2] 4 5 0,
   hearing docketKey [2,1] 4 5 0,
   hearing docketKey [2,0] 4 5 0,
   hearing docketKey [0,2] 4 5 0,
   hearing docketKey [0,0] 4 5 0,
   hearing docketKey [2,2] 4 5 0]

def actual (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  findings (record a b 0 6) ev.knownThrough

def separate (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  if a==0 || b==0 then one [2,90,1] else if a+b==2 then one [1,0,0] else one [3,0,2]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [kindN,money,dutyN] =>
    money==90*bit (kindN==2) && (dutyN==2)==(kindN==3) && (money>0)==(dutyN==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0]],[[2,90,1]],[[2,90,1]],[[3,0,2]],[[3,0,2]],[[2,90,1]],[[2,90,1]],[[2,90,1]],[[3,0,2]]] := by
  rw [trial.replay checked]
  rfl
end P232

namespace P233
/- 5.10/2 · 287:35 · Obligations.Audit.BookPointLoss.burden
Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Закрытие исследования и неустранённая неопределённость
Сарбаш о бремени доказывания. Время прекращения приёма материалов следует принятой процессуальной модели.
Первая оценка положительная. Подтверждение всех мер датируется отдельно, ноль означает, что его нет. При закрытии используется комплект к этому моменту.
Поля фактов · arrived:доказательство;endN:закрытие;seen:известно по
Поля ведомости · kindN:1 нет вины 3 пробел 4 вина не опровергнута;money:убытки;dutyN:1 взыскать 2 открыто
Одинаковый дефицит доказательств до 5 оставляет сумму открытой, по закрытии даёт 90. Документ 6 учитывается при закрытии 6.
Новое рассмотрение и допустимость позднего документа вне этого цикла не решены. -/
def docketKey : String := "Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Закрытие исследования и неустранённая неопределённость"

def inputs : List Input :=
  [hearing docketKey [0,5] 4 5 0,
   hearing docketKey [0,5] 4 4 0,
   hearing docketKey [5,5] 4 5 0,
   hearing docketKey [6,5] 4 5 0,
   hearing docketKey [6,5] 4 6 0,
   hearing docketKey [6,6] 4 6 0,
   hearing docketKey [0,6] 4 5 0,
   hearing docketKey [4,5] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let arrived := ev.history.2.getD 0 0
  let endN := ev.history.2.getD 1 0
  let b := if arrived==0 then ClaimTransfer.Statutory.Evidence.pending else fact 1 arrived
  let f := record 1 2 0 endN
  let c := {f with factsAt := fun t => {f.factsAt t with care := ⟨fact 1 4,b⟩}}
  findings c ev.knownThrough

def separate (ev : Input) : Outcomes :=
  let arrived := ev.history.2.getD 0 0
  let endN := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  if arrived>0 && arrived≤min endN seen then one [1,0,0] else if seen<endN then one [3,0,2] else one [4,90,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [kindN,money,dutyN] =>
    money==90*bit (kindN==4) && (kindN==3)==(dutyN==2) && (money>0)==(dutyN==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[4,90,1]],[[3,0,2]],[[1,0,0]],[[4,90,1]],[[4,90,1]],[[1,0,0]],[[3,0,2]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P233

namespace P234
/- 5.10/3 · 288:21 · Obligations.Responsibility.businessCareAlone
Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Предприниматель принял все меры
Сарбаш об ответственности предпринимателя. Существенны характер и период препятствия.
Заботливость и принятие мер установлены, исследование закрыто 6. Прочие признаки чрезвычайного обстоятельства доказаны, варьируются причина и конец препятствия.
Поля фактов · biz:бизнес;causeN:0 нет 1 внешнее 2 срыв поставщика;untilN:конец препятствия;seen:известно по
Поля ведомости · kindN:1 нет вины 3 пробел 5 риск 6 освобождение;money:убытки;dutyN:1 взыскать 2 открыто
Принятые меры освобождают в обычном режиме. Срыв поставщика при бизнесе не даёт эффекта внешнего препятствия. В день окончания препятствие уже не активно.
Модель не квалифицирует форс-мажор по названию события. Остальные признаки в этом опыте фиксированы. -/
def docketKey : String := "Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Предприниматель принял все меры"

def inputs : List Input :=
  [hearing docketKey [1,0,5] 4 6 0,
   hearing docketKey [0,0,5] 4 6 0,
   hearing docketKey [1,1,5] 4 6 0,
   hearing docketKey [1,2,5] 4 6 0,
   hearing docketKey [1,1,4] 4 6 0,
   hearing docketKey [1,0,5] 4 5 0,
   hearing docketKey [1,1,5] 4 5 0]

def actual (ev : Input) : Outcomes :=
  let biz := ev.history.2.getD 0 0
  let causeN := ev.history.2.getD 1 0
  let untilN := ev.history.2.getD 2 0
  let f := record 1 1 biz 6
  let h := {BookForce.event 4 4 4 4 3 untilN with cause := if causeN==1 then .externalEvent else .supplierDefault}
  let c := {f with factsAt := fun t => {f.factsAt t with obstacles := if causeN==0 then [] else [h]}}
  findings c ev.knownThrough

def separate (ev : Input) : Outcomes :=
  let biz := ev.history.2.getD 0 0
  let causeN := ev.history.2.getD 1 0
  let untilN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  if causeN==1 && untilN>4 then one [6,0,0] else if biz==0 then one [1,0,0] else
  if seen<6 then one [3,0,2] else one [5,90,1]

def balance (ev : Input) (sheet : Record) : Bool :=
  let causeN := ev.history.2.getD 1 0
  let untilN := ev.history.2.getD 2 0
  match sheet with
  | [kindN,money,dutyN] =>
    (money>0)==(dutyN==1) && money==90*bit (kindN==5) && (kindN==6)==(causeN==1 && untilN>4)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[5,90,1]],[[1,0,0]],[[6,0,0]],[[5,90,1]],[[5,90,1]],[[3,0,2]],[[6,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P234

namespace P235
/- 5.10/4 · 290:6 · Obligations.Audit.BookPointLoss.intent
Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Единое доказательство умысла для основания и предела
Сарбаш об умысле и оговорке. Неподтверждённое отсутствие умысла разделено с доказанным умыслом по процессуальной модели проекта.
Оговорка на 30 до нарушения, ущерб 90. Отдельно сообщены степень вины и наличие доказательства отсутствия умысла. Закрытие 6. Доказательство неосторожности несовместимо с установленным умыслом.
Поля фактов · grade:0 нет 1 умысел 2 неосторожность;negative:прямое доказательство отсутствия умысла;capN:предел
Поля ведомости · resultN:1 умысел 2 применим 3 отсутствие не доказано 4 конфликт;due:расчёт;gapN:открыто
Доказанный умысел исключает применение предела. При противоречащих материалах расчёт блокируется с отдельной причиной.
Коллизия сведений об умысле является конфликтом доказательств, не двумя законными взысканиями. -/
def docketKey : String := "Эпизод неправомерного поведения 3 в день 4, денежная статья 7 на 90 по той же обязанности 2. Вход 2 в полях доказательств означает отсутствие вывода. В денежной ведомости 2 означает, что расчёт не решён. · Единое доказательство умысла для основания и предела"

def inputs : List Input :=
  [hearing docketKey [1,0,30] 4 6 0,
   hearing docketKey [2,0,30] 4 6 0,
   hearing docketKey [0,0,30] 4 6 0,
   hearing docketKey [0,1,30] 4 6 0,
   hearing docketKey [1,1,30] 4 6 0,
   hearing docketKey [1,0,0] 4 6 0,
   hearing docketKey [2,0,0] 4 6 0,
   hearing docketKey [1,0,100] 4 6 0]

def actual (ev : Input) : Outcomes :=
  let grade := ev.history.2.getD 0 0
  let negative := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let g := if grade==0 then none else some (atDay 5,if grade==1 then Responsibility.Grade.intentional else .ordinaryNegligence)
  let f := record 0 0 0 6
  let c := {f with factsAt := fun t => {f.factsAt t with grade := g,noIntent := if on negative then fact 1 5 else .pending}}
  let terms : LimitTerms Nat Nat := ⟨lossRef,none,some ⟨6,atDay 1,capN,fact 0 4,fact 0 4,.pending,fact 0 4,none⟩⟩
  let input := {expense with limitTerms := some terms}
  match c.fileAt input ev.knownThrough,c.award input (some lossRef) ev.cut ev.knownThrough (fun _ n => n) with
  | .ok x,.ok z =>
    let y := match x.limitTerms.map (fun r => r.clauseStatus ev.cut ev.knownThrough) with
      | some .void401 => 1 | some .applies => 2 | some .absenceNotProved => 3 | _ => 0
    one [y,z.damages,0]
  | _,.error .liabilityEvidence => if c.decide ev.cut ev.knownThrough == .conflicting then one [4,0,1] else []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let grade := ev.history.2.getD 0 0
  let negative := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  if grade==1 && negative==1 then one [4,0,1] else if grade==1 then one [1,90,0]
  else if grade==0 && negative==0 then one [3,90,0] else one [2,min capN 90,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let capN := ev.history.2.getD 2 0
  match sheet with
  | [resultN,due,gapN] =>
    (gapN==1)==(resultN==4) && due≤90 && (resultN != 2 || due≤capN) && (resultN != 1 || due==90)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,90,0]],[[2,30,0]],[[3,90,0]],[[2,30,0]],[[4,0,1]],[[1,90,0]],[[2,0,0]],[[1,90,0]]] := by
  rw [trial.replay checked]
  rfl
end P235

end Obligations.Audit.Trial272.Fault
