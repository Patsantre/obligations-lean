import Audit.Trial272.Kernel
import Audit.BookTermsAuthority
import Audit.BookTermsFees
import Audit.BookTermsParts

namespace Obligations.Audit.Trial272.Terms
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookTerms UnilateralExercise

def authority : Option Origin → Nat
  | none => 0
  | some .mandatoryLaw => 1
  | some .dispositiveLaw => 2
  | some .contract => 3
def decision (p : Parties) (g : Grant) (delivered : Bool) (day : Nat) : Outcomes :=
  let collect := fun o =>
    let k := authority o
    let d := if k > 0 && delivered then 5+g.noticeDays else 0
    [k,d,bit (d > 0 && d ≤ day)]
  match reported p g with
  | some o => one (collect o)
  | none => [collect (resolve false p g),collect (resolve true p g)]

namespace P020
/- 2.4/1 · 43:43 · Obligations.Audit.BookTerms.extends_origin
Отказ 10 от договора 7 в адрес 20 при двух предпринимателях
Сарбаш об основаниях одностороннего действия. Пара охвачена классификацией проекта.
Прямое право 0 отсутствует, 1 императивное, 2 диспозитивное. Уведомление в день 5, срок ожидания 2. Оговорка при наличии действительна.
Поля фактов · law:прямое право;term:условие;received:вручено;cut:оценка
Поля ведомости · srcId:0 нет 1 императивное 2 диспозитивное 3 договор;date:день эффекта;effect:вступило в силу
Доставка без права не создаёт эффекта. Изменение источника не сдвигает одинаковый срок. Отсутствие доставки сохраняет само право.
В день 6 известна плановая дата эффекта. Иные препятствия осуществлению исключены. -/
def docketKey : String := "Отказ 10 от договора 7 в адрес 20 при двух предпринимателях"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 7 20 0,
   hearing docketKey [0,1,1] 7 20 0,
   hearing docketKey [2,1,1] 7 20 0,
   hearing docketKey [0,0,1] 7 20 0,
   hearing docketKey [1,0,1] 7 20 0,
   hearing docketKey [1,1,0] 7 20 0,
   hearing docketKey [1,1,1] 6 20 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let term := ev.history.2.getD 1 0
  let received := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let basis : StatutoryRight := if law == 1 then .mandatory else if law == 2 then .dispositive else .none
  let g : Grant := {direct := basis,clause := on term,noticeDays := 2}
  decision ⟨true,true⟩ g (on received) cut

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let term := ev.history.2.getD 1 0
  let received := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let a : Agreement Nat Unit := ⟨"7",10,20,.both,fun _ => ⟨match law with | 0 => .none | 1 => .mandatory | _ => .dispositive,on term,false,true,2,0⟩⟩
  let n : Notice a := ⟨(),if on received then .received 5 else .undelivered,true,false⟩
  one [authority (a.origin ()),(a.effectiveDay n).getD 0,bit (a.inEffect n cut)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let received := ev.history.2.getD 2 0
  match sheet with
  | [srcId,date,effect] =>
    effect ≤ received && (srcId != 0 || date+effect == 0) && (date == 0 || date == 7)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,7,1]],[[3,7,1]],[[2,7,1]],[[0,0,0]],[[1,7,1]],[[1,0,0]],[[1,7,0]]] := by
  rw [trial.replay checked]
  rfl
end P020

namespace P021
/- 2.4/2 · 44:28 · Obligations.Audit.BookTerms.mixed
Оговорка об отказе при разном статусе участников 10 и 20
Сарбаш для смешанной пары. Для двух непредпринимателей показано расхождение двух реконструкций.
Вручение на 5-й день, ожидание 2. Прямого права нет. Специальное разрешение относится только к включению оговорки. Код 1 стороны означает связь с бизнесом.
Поля фактов · actor:10;other:20;permit:специальное разрешение;term:включено
Поля ведомости · srcId:0 нет 1 императивное 2 диспозитивное 3 договор;date:день эффекта;effect:вступило в силу
Когда предприниматель только 10, нужно разрешение. Если оба вне бизнеса, без специального основания проект оставляет выбор открытым.
Открытая пара кодирует конкуренцию реконструкций. Юридическая квалификация предпринимательской цели на входе. -/
def docketKey : String := "Оговорка об отказе при разном статусе участников 10 и 20"

def inputs : List Input :=
  [hearing docketKey [0,1,0,1] 20 20 0,
   hearing docketKey [1,1,0,1] 20 20 0,
   hearing docketKey [1,0,0,1] 20 20 0,
   hearing docketKey [1,0,1,1] 20 20 0,
   hearing docketKey [1,0,1,0] 20 20 0,
   hearing docketKey [0,0,0,1] 20 20 0,
   hearing docketKey [0,0,0,0] 20 20 0,
   hearing docketKey [0,1,0,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let other := ev.history.2.getD 1 0
  let permit := ev.history.2.getD 2 0
  let term := ev.history.2.getD 3 0
  let g : Grant := {clause := on term,speciallyPermittedClause := on permit,noticeDays := 2}
  decision ⟨on actor,on other⟩ g true ev.cut.day

def separate (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let other := ev.history.2.getD 1 0
  let permit := ev.history.2.getD 2 0
  let term := ev.history.2.getD 3 0
  let yes := [3,7,1]
  let no := [0,0,0]
  if term == 0 then one no else if other+permit > 0 then one yes else if actor == 1 then one no else [no,yes]

def balance (ev : Input) (sheet : Record) : Bool :=
  let term := ev.history.2.getD 3 0
  match sheet with
  | [srcId,date,effect] =>
    date == 7*effect && srcId == 3*effect && effect ≤ term
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,7,1]],[[3,7,1]],[[0,0,0]],[[3,7,1]],[[0,0,0]],[[0,0,0],[3,7,1]],[[0,0,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P021

namespace P022
/- 2.4/3 · 46:44 · Obligations.Audit.BookTerms.subscription_exact
Годовая подписка между предпринимателями, отказ абонента
Сарбаш, сопоставление с поздней трактовкой проекта. 0 книга, 1 Пленум 54. Распределение внесённого реконструировано.
Начисление 30 за месяц, право договорное. Отдельно моделируется отказ вследствие нарушения контрагента. Платёж предназначен только для этой платы.
Поля фактов · received:получено;wait:ожидание;paid:внесено;cut:срез;mode:прочтение;breach:отказ вызван нарушением контрагента
Поля ведомости · fee:начислено;used:зачтено;rest:долг;extra:нераспределено;openN:при 1 начисление и распределение неизвестны, нули служебные
До истечения срока внесённое не распределяется. В день 8 при получении в 5 и ожидании 3 появляется долг. В обычной подписке трактовки совпадают. После вступления отказа в силу при нарушении контрагента основной текст оставляет плату открытой, поздняя трактовка исключает её.
Вариант со встречным нарушением выходит за условия subscription_exact. Сравнение опирается на assessedFee. Судьба переплаты и обоснованность размера платы вынесены за пределы. -/
def docketKey : String := "Годовая подписка между предпринимателями, отказ абонента"

def inputs : List Input :=
  [hearing docketKey [5,3,10,0] 8 20 0,
   hearing docketKey [5,3,10,0] 7 20 0,
   hearing docketKey [6,3,10,0] 8 20 0,
   hearing docketKey [5,4,10,0] 8 20 0,
   hearing docketKey [5,3,37,0] 8 20 0,
   hearing docketKey [5,3,10,0] 8 20 1,
   hearing docketKey [5,3,10,0] 7 20 1,
   hearing docketKey [5,3,10,0] 9 20 0,
   hearing docketKey [5,3,10,1] 8 20 0,
   hearing docketKey [5,3,10,1] 8 20 1,
   hearing docketKey [5,3,10,1] 7 20 0,
   hearing docketKey [5,3,10,1] 7 20 1,
   hearing docketKey [5,3,37,1] 8 20 0]

def actual (ev : Input) : Outcomes :=
  let received := ev.history.2.getD 0 0
  let wait := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let breach := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let mode := ev.reading
  let normal := subscription 30 wait (.received received)
  let h := {normal with notice := {normal.notice with causedByOtherBreach := on breach}}
  let due := UnilateralConsistency.assessedFee h cut (if mode == 0 then .sarbash else .plenum54)
  match settle due paid with
  | none => one [0,0,0,0,1]
  | some b => one [due.getD 0,b.credited,b.remaining,b.surplus,0]

def separate (ev : Input) : Outcomes :=
  let received := ev.history.2.getD 0 0
  let wait := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let breach := ev.history.2.getD 3 0
  let cut := ev.cut.day
  let mode := ev.reading
  if cut ≥ received+wait && breach==1 && mode==0 then one [0,0,0,0,1] else
  let n := if cut ≥ received+wait && breach==0 then 30 else 0
  one [n,paid-(paid-n),n-paid,paid-n,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  let breach := ev.history.2.getD 3 0
  let mode := ev.reading
  match sheet with
  | [fee,used,rest,extra,openN] =>
    if on openN then breach==1 && mode==0 && fee+used+rest+extra==0 else used+rest == fee && used+extra == paid && rest*extra == 0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,10,20,0,0]],[[0,0,0,10,0]],[[0,0,0,10,0]],[[0,0,0,10,0]],[[30,30,0,7,0]],[[30,10,20,0,0]],[[0,0,0,10,0]],[[30,10,20,0,0]],[[0,0,0,0,1]],[[0,0,0,10,0]],[[0,0,0,10,0]],[[0,0,0,10,0]],[[0,0,0,0,1]]] := by
  rw [trial.replay checked]
  rfl
end P022

namespace P023
/- 2.5/§ · 47:41 · Obligations.Audit.BookTerms.joint_part
Возврат предмета обогащения 100 с вопросом о делимости
Сарбаш о делимости. Сопоставлены общее правило 311 из 1.2/2 и его сужение.
Иных исключений нет. Полная передача всегда вне вопроса о части. При неделимости сравнивается предъявленное как часть с формальным количеством. Ответ 0 вопрос вне 311, 1 отказ допустим, 2 принять обязательно.
Поля фактов · physical:делимо физически;together:требуется одновременность;qty:предложено;permit:обычай разрешает
Поля ведомости · simple:старое правило;limited:с учётом делимости;shared:есть общий ответ;canUse:обязательный объём по уточнённому
При 40 из 100 и неделимости старое и суженное правила не имеют общего исхода. После явного ограничения 311 остаётся результат вне нормы. При полной сумме расхождение исчезает.
Это конфликт неограниченной композиции. Совместимость таблицы относится к разделённым областям, не устраняет конфликт двух исходных правил. -/
def docketKey : String := "Возврат предмета обогащения 100 с вопросом о делимости"

def inputs : List Input :=
  [hearing docketKey [1,0,40,1] 20 20 0,
   hearing docketKey [0,0,40,1] 20 20 0,
   hearing docketKey [1,1,40,1] 20 20 0,
   hearing docketKey [1,0,100,1] 20 20 0,
   hearing docketKey [0,0,100,1] 20 20 0,
   hearing docketKey [1,0,40,0] 20 20 0,
   hearing docketKey [1,1,40,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let physical := ev.history.2.getD 0 0
  let together := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let permit := ev.history.2.getD 3 0
  let d := division (on physical) (on together)
  let simple := if qty > 0 && qty < 100 then 1+permit else 0
  let narrow := if d == Division.divisible then simple else 0
  one [simple,narrow,bit (simple == narrow),if narrow == 2 then qty else 0]

def separate (ev : Input) : Outcomes :=
  let physical := ev.history.2.getD 0 0
  let together := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let permit := ev.history.2.getD 3 0
  if qty == 100 then one [0,0,1,0]
  else
    let enabled := physical*(1-together)
    one [1+permit,enabled*(1+permit),enabled,qty*permit*enabled]

def balance (ev : Input) (sheet : Record) : Bool :=
  let qty := ev.history.2.getD 2 0
  match sheet with
  | [simple,limited,shared,canUse] =>
    limited ≤ simple && shared == bit (simple==limited) && canUse == qty * bit (limited == 2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,2,1,40]],[[2,0,0,0]],[[2,0,0,0]],[[0,0,1,0]],[[0,0,1,0]],[[1,1,1,0]],[[1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

open PartialPerformanceConsistency Consistency Composition
def indivisible : Assessment History Unit :=
  ⟨⟨⟨False,False,fun _ _ => True⟩,⟨2,1⟩⟩,atDay 20,atDay 20,()⟩
theorem noCommon :
    ¬ ∃ o, Witness partialOffer indivisible o ∧ Witness partialOffer (restricted .impossible indivisible) o := by
  rw [joint_part _ _ (show partialOffer.admissible indivisible from rfl)]
  simp [indivisible,PartialPerformance.EnrichmentCase.Applies311,PartialPerformance.Offer.IsPart]
end P023

end Obligations.Audit.Trial272.Terms
