import Audit.Trial272.Kernel
import Audit.BookEarnestAssessment
import Audit.BookEarnestTests
import Obligations.EarnestMoney

namespace Obligations.Audit.Trial272.Earnest
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open EarnestMoney
def kindCode (x : Kind) := match x with
  | .noPayment => 0
  | .advance => 1
  | .earnest => 2
  | .unallocated => 3
def wording (x : Nat) : Meaning := if x==2 then .earnest else if x==1 then .advance else .unclear

namespace P152
/- 3.25/1 · 197:38 · Obligations.Audit.BookEarnest.reads
Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Оценка первоначальной воли после нового доказательства
Сарбаш о действительном назначении. Приоритет последующей установленной общей воли над текстом — реконструкция исходной модели.
Чек 50 в счёт цены. Письменное доказательство доступно с 2, установленное толкование с 3. Содержание 0 неясно, 1 аванс, 2 задаток. Оценка платежей всегда на 1.
Поля фактов · textN:текст;finding:толкование;seen:сведения по
Поля ведомости · kindN:1 аванс 2 задаток;evidence:есть доказательная функция;secured:с обеспечением
Одна выписка последовательно даёт аванс, задаток и снова аванс. После установления общей воли прежний текст не меняет обеспечительную функцию.
Новая оценка первоначального назначения не является новой выплатой. Правила допустимости каждого доказательства на входе. -/
def docketKey : String := "Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Оценка первоначальной воли после нового доказательства"

def inputs : List Input :=
  [hearing docketKey [2,1] 1 3 0,
   hearing docketKey [2,1] 1 2 0,
   hearing docketKey [2,1] 1 1 0,
   hearing docketKey [2,2] 1 3 0,
   hearing docketKey [1,2] 1 3 0,
   hearing docketKey [2,0] 1 3 0,
   hearing docketKey [0,1] 1 3 0,
   hearing docketKey [0,1] 1 2 0,
   hearing docketKey [1,1] 1 2 0,
   hearing docketKey [1,1] 1 3 0]

def actual (ev : Input) : Outcomes :=
  let textN := ev.history.2.getD 0 0
  let finding := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  let e : Evidence := {writing := some (⟨2,1⟩,wording textN),finding := some (⟨3,1⟩,wording finding)}
  let f := {BookEarnest.price with evidence := e}
  match f.assessThrough ⟨1,1⟩ ⟨seen,1⟩ with
  | .ok q => one [kindCode q.kind,bit (q.evidenceOfConclusion == some "покупка"),if q.security.isSome then q.paid else 0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let textN := ev.history.2.getD 0 0
  let finding := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  let x := bit ((seen==2 && textN==2) || (seen≥3 && finding==2))
  one [1+x,x,50*x]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [kindN,evidence,secured] =>
    kindN==1+evidence && secured==50*evidence
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0]],[[2,1,50]],[[1,0,0]],[[2,1,50]],[[2,1,50]],[[1,0,0]],[[1,0,0]],[[1,0,0]],[[1,0,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P152

namespace P153
/- 3.25/2 · 199:3 · Obligations.Audit.BookEarnest.reads
Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Дата подтверждения письменной формы
Сарбаш о письменной форме независимо от суммы. Программная реконструкция отделяет установленное назначение от доказанности формы.
Тот же чек на 50. Письменный текст говорит о задатке. Независимое установление назначения может стать доступно раньше. Момент оценки внутри дня 1.
Поля фактов · writingDay:день текста;independent:отдельное подтверждение с 1;seen:известно по
Поля ведомости · written:форма подтверждена;kindN:1 аванс 2 задаток;gap:задаток без подтверждения формы
День получения включён. Иное доказательство меняет назначение до получения текста, но само по себе не подтверждает письменной формы.
Код gap=1 указывает на требующую правовой проверки ситуацию в модели. Полные последствия несоблюдения формы из неё не выводим. -/
def docketKey : String := "Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Дата подтверждения письменной формы"

def inputs : List Input :=
  [hearing docketKey [2,0] 1 2 0,
   hearing docketKey [2,0] 1 1 0,
   hearing docketKey [2,1] 1 1 0,
   hearing docketKey [2,1] 1 2 0,
   hearing docketKey [3,0] 1 2 0,
   hearing docketKey [1,0] 1 1 0]

def actual (ev : Input) : Outcomes :=
  let writingDay := ev.history.2.getD 0 0
  let independent := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  let e : Evidence := {writing := some (⟨writingDay,1⟩,.earnest),finding := if on independent then some (⟨1,1⟩,.earnest) else none}
  match ({BookEarnest.price with evidence := e} : EarnestMoney.File String String).assessThrough ⟨1,1⟩ ⟨seen,1⟩ with
  | .ok q => one [bit q.hasWrittenText,kindCode q.kind,bit (q.security.isSome && !q.hasWrittenText)]
  | .error _ => []

def separate (ev : Input) : Outcomes :=
  let writingDay := ev.history.2.getD 0 0
  let independent := ev.history.2.getD 1 0
  let seen := ev.knownThrough.day
  let textAvailable := bit (writingDay≤seen)
  one [textAvailable,1+max textAvailable independent,independent*(1-textAvailable)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [written,kindN,gap] =>
    written+gap≤1 && kindN==1+written+gap
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,2,0]],[[0,1,0]],[[0,2,1]],[[1,2,0]],[[0,1,0]],[[1,2,0]]] := by
  rw [trial.replay checked]
  rfl
end P153

namespace P154
/- 3.25/3 · 199:23 · Obligations.EarnestMoney.presumption
Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Неясное назначение положительного платежа
Сарбаш, презумпция аванса при сомнении в переданной сумме в счёт цены.
Известна одна операция с меткой условия. Цена 100. Значение 0 неясное назначение, 1 аванс, 2 задаток. При чужом номере договора операция в цену не входит.
Поля фактов · amount:чек;purposeN:запись;key:этот договор
Поля ведомости · kindN:0 нет 1 аванс 2 задаток;rest:ещё цена;secured:сумма обеспечения
Неясная и прямо авансовая запись дают одинаковый остаток. Подтверждённый задаток обеспечивает, но не вычитается из цены второй раз. Без платежа нет аванса.
Здесь только платёж в цену без переплаты, не платёж по предварительному договору. -/
def docketKey : String := "Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Неясное назначение положительного платежа"

def inputs : List Input :=
  [hearing docketKey [50,0,1] 1 1 0,
   hearing docketKey [0,0,1] 1 1 0,
   hearing docketKey [50,1,1] 1 1 0,
   hearing docketKey [50,2,1] 1 1 0,
   hearing docketKey [50,0,0] 1 1 0,
   hearing docketKey [1,0,1] 1 1 0,
   hearing docketKey [100,0,1] 1 1 0]

def actual (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let purposeN := ev.history.2.getD 1 0
  let key := ev.history.2.getD 2 0
  let p : EarnestMoney.Payment String String := ⟨if on key then "покупка" else "иной","руб","клиент","магазин",⟨1,1⟩,amount,.underClause⟩
  let f := {BookEarnest.price with payments := [("чек",p)],evidence := {writing := some (⟨1,1⟩,wording purposeN)}}
  match f.assess ⟨1,1⟩ with
  | .ok q =>
    match onConclusion f.purpose q.kind true .ordinary with
    | .ok .price => one [kindCode q.kind,100-q.paid,if q.security.isSome then q.paid else 0]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let amount := ev.history.2.getD 0 0
  let purposeN := ev.history.2.getD 1 0
  let key := ev.history.2.getD 2 0
  let n := key*amount
  one [if n==0 then 0 else max 1 purposeN,100-n,n*bit (purposeN==2)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let amount := ev.history.2.getD 0 0
  let key := ev.history.2.getD 2 0
  match sheet with
  | [kindN,rest,secured] =>
    rest+key*amount==100 && (secured==0 || kindN==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,50,0]],[[0,100,0]],[[1,50,0]],[[2,50,50]],[[0,100,0]],[[1,99,0]],[[1,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P154

namespace P155
/- 3.25/4 · 200:30 · Obligations.Audit.BookEarnest.preliminary_test
Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Обеспечение обязанности заключить основной договор
Сарбаш о предварительном договоре и оговорке специального закона. Назначение после заключения при отсутствии обязанности платить отдельно требует толкования.
Задаточный текст и 50 переданы в день 1, обещают обе стороны. Специальный режим 1 допускает, 0 исключает, 2 не определён. Исследуется дальнейшее заключение основного договора.
Поля фактов · law:режим;payer:клиент должен цену;rule:0 обычное 1 спор о назначении
Поля ведомости · kindN:2 задаток 3 не распределено 4 закон открыт;bound:сторон обеспечено;dest:1 цена 2 вернуть 3 иное 4 спор 0 открыто
При разрешении обеспечены обе стороны. После заключения сумма идёт в цену обязанного плательщика. Когда особый закон не проверен, исход открыт.
Нулевое число установленных сторон при неизвестности закона не означает недействительности. Спор о назначении после заключения оставлен отдельно. -/
def docketKey : String := "Клиент перечисляет магазину рубли по договору «покупка» в первый момент дня 1. Чек, письменный текст и последующее установление общей воли учитываются раздельно · Обеспечение обязанности заключить основной договор"

def inputs : List Input :=
  [hearing docketKey [1,1,0] 1 1 0,
   hearing docketKey [0,1,0] 1 1 0,
   hearing docketKey [2,1,0] 1 1 0,
   hearing docketKey [1,0,0] 1 1 0,
   hearing docketKey [1,0,1] 1 1 0,
   hearing docketKey [1,1,1] 1 1 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let payer := ev.history.2.getD 1 0
  let rule := ev.history.2.getD 2 0
  let f := BookEarnest.preliminary (if law==2 then none else some (on law))
  match f.assess ⟨1,1⟩ with
  | .error .specialLaw => one [4,0,0]
  | .ok q =>
    let k := match q.security with
      | some s => bit (s.covers "клиент")+bit (s.covers "магазин")
      | none => 0
    let d := match onConclusion f.purpose q.kind (on payer) (if on rule then .interpretationRequired else .ordinary) with
      | .ok .price => 1
      | .ok .giver => 2
      | .ok .other => 3
      | .error .disposition => 4
      | _ => 9
    one [kindCode q.kind,k,d]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let payer := ev.history.2.getD 1 0
  let rule := ev.history.2.getD 2 0
  if law==2 then one [4,0,0] else if law==0 then one [3,0,3] else one [2,2,if payer==1 then 1 else 2+2*rule]

def balance (ev : Input) (sheet : Record) : Bool :=
  let payer := ev.history.2.getD 1 0
  match sheet with
  | [kindN,bound,dest] =>
    bound==2*bit (kindN==2) && (dest !=1 || payer==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,2,1]],[[3,0,3]],[[4,0,0]],[[2,2,2]],[[2,2,4]],[[2,2,1]]] := by
  rw [trial.replay checked]
  rfl
end P155

end Obligations.Audit.Trial272.Earnest
