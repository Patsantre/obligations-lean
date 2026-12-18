import Audit.Trial272.Kernel
import Audit.BookRanksBanks
import Audit.BookRanksPact
import Audit.BookRanksSources

namespace Obligations.Audit.Trial272.Ranks
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookRanks
def ledger (x y : Row) (face : Nat) (informed signed : Bool) : Pact Nat Nat Nat :=
  ⟨10,1,20,face,7,[⟨8,10,1,30,x⟩,⟨9,10,1,40,y⟩],informed,signed⟩

def bankA : Row := ⟨50,20,15,8,by decide,by decide,by decide⟩
def bankB : Row := ⟨40,16,10,3,by decide,by decide,by decide⟩
theorem validScope (x y : Row) (face : Nat) (v : Bool) : scope (ledger x y face v false) := by
  simp [ledger,scope,distinct]

namespace P015
/- 2.1/§ · 37:10 · Obligations.Audit.BookRanks.proper_exact
Поставка 10 единиц в пункт 7 покупателю 20 по сделке 9
Сарбаш о надлежащем исполнении. В проекте выбор первичных требований ведётся по каждому вопросу отдельно.
Закон при наличии предписывает 12, договор при наличии 10. Обычай даёт 8 и место 7. Первичные источники при несовместимости требуют предварительного разрешения. Уровень коллизии показан отдельно.
Поля фактов · agreed:есть условие;law:есть закон;qty:количество;place:пункт
Поля ведомости · proper:надлежащее;badQty:отклонение количества;badPlace:отклонение места;conflict:несовместимые первичные
Договор меняет только количество. Без него и закона действует обычай. Пара 10 и 12 не допускает ни одного надлежащего предложения, при этом оценка данного предложения однозначна.
Конфликт двух исходных стандартов не разрешён автоматически. Это препятствие к надлежащему исполнению, не два взаимоисключающих решения модели. -/
def docketKey : String := "Поставка 10 единиц в пункт 7 покупателю 20 по сделке 9"

def inputs : List Input :=
  [hearing docketKey [1,0,10,7] 20 20 0,
   hearing docketKey [0,0,10,7] 20 20 0,
   hearing docketKey [0,0,8,7] 20 20 0,
   hearing docketKey [1,0,10,9] 20 20 0,
   hearing docketKey [1,1,10,7] 20 20 0,
   hearing docketKey [0,1,10,7] 20 20 0,
   hearing docketKey [0,1,12,7] 20 20 0]

def standards (terms law : Bool) : Sources (fun _ : Bool => Nat)
  | false,.terms => if terms then some 10 else none
  | false,.statute => if law then some 12 else none
  | false,.custom => some 8
  | true,.custom => some 7
  | _,_ => none
def requirements (s : Sources (fun _ : Bool => Nat)) (q : Bool) :=
  let sources := [Source.terms,.statute,.otherAct,.custom,.usual]
  let prim := (sources.filter primarySource).filterMap (s q)
  if prim.isEmpty then (sources.filter (!primarySource ·)).filterMap (s q) else prim

def actual (ev : Input) : Outcomes :=
  let agreed := ev.history.2.getD 0 0
  let law := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let place := ev.history.2.getD 3 0
  let s := standards (on agreed) (on law)
  let a := requirements s false
  let b := requirements s true
  let qa := a.all (· == qty)
  let qb := b.all (· == place)
  one [bit (qa && qb),bit (!qa),bit (!qb),bit (a.eraseDups.length > 1)]

def separate (ev : Input) : Outcomes :=
  let agreed := ev.history.2.getD 0 0
  let law := ev.history.2.getD 1 0
  let qty := ev.history.2.getD 2 0
  let place := ev.history.2.getD 3 0
  let clash := agreed*law
  let x := if agreed == 1 then 10 else if law == 1 then 12 else 8
  let fail := clash == 1 || x != qty
  one [bit (!fail && place == 7),bit fail,bit (place != 7),clash]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [proper,badQty,badPlace,conflict] =>
    proper == bit (badQty+badPlace == 0) && conflict ≤ badQty
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0,0]],[[0,1,0,0]],[[1,0,0,0]],[[0,0,1,0]],[[0,1,0,1]],[[0,1,0,0]],[[1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem incompatible : ¬ ∃ t, (rules (standards true true)).Proper t := by
  rintro ⟨t,h⟩
  have f := (proper_exact _ _).mp h
  have x : t false = 10 := f false .terms 10 ⟨rfl,Or.inl rfl⟩
  have y : t false = 12 := f false .statute 12 ⟨rfl,Or.inl rfl⟩
  exact (by decide : (10:Nat) ≠ 12) (x.symm.trans y)
end P015

namespace P016
/- 2.2/1 · 38:41 · Obligations.Audit.BookRanks.single_scope
Достаточность долга старшего для двух обещаний
Сарбаш о соглашении кредиторов. Числовое ограничение общего резерва является реконструкцией.
Заёмщик 10, старший 20 по долгу 7, младшие 30 и 40 по долгам 8 и 9 в одной валюте. Младшие из полученных 20 и 16 обещали 15 и 10, фактически переслали 8 и 3. Платежи вычитаются у получившего их банка. За пределом нет общей позиции.
Поля фактов · face:долг 7;notice:должник информирован
Поля ведомости · valid:есть позиция;gap:не хватает;senior:остаток старшего при допуске;left:ещё переслать при допуске
Ровно 25 достаточно. При 24 две по отдельности выполнимые договорённости дают дефицит 1. Сведения должника не восполняют его.
Несоблюдение лимита означает неприемлемый набор условий для общего распределения. Правовые последствия превышения вынесены за пределы. -/
def docketKey : String := "Достаточность долга старшего для двух обещаний"

def inputs : List Input :=
  [hearing docketKey [25,0] 20 20 0,
   hearing docketKey [24,0] 20 20 0,
   hearing docketKey [26,0] 20 20 0,
   hearing docketKey [25,1] 20 20 0,
   hearing docketKey [24,1] 20 20 0,
   hearing docketKey [15,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let face := ev.history.2.getD 0 0
  let notice := ev.history.2.getD 1 0
  let p := ledger bankA bankB face (on notice) false
  let rows := p.junior.map Entry.row
  let reserve := total Row.promised rows
  if reserve ≤ p.seniorFace then one [1,0,face - total Row.sent rows,total pending rows]
  else one [0,reserve-face,0,0]

def separate (ev : Input) : Outcomes :=
  let face := ev.history.2.getD 0 0
  if face < 25 then one [0,25-face,0,0] else one [1,0,face-11,14]

def balance (ev : Input) (sheet : Record) : Bool :=
  let face := ev.history.2.getD 0 0
  match sheet with
  | [valid,gap,senior,left] =>
    valid == bit (gap == 0) && left ≤ senior && (valid == 0 || senior+11 == face)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,14,14]],[[0,1,0,0]],[[1,0,15,14]],[[1,0,14,14]],[[0,1,0,0]],[[0,10,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem limitExact (n : Nat) (v : Bool) :
    (∃ out, valid (ledger bankA bankB n v false) out) ↔ 25 ≤ n := by
  rw [single_scope, and_iff_right (validScope _ _ _ _)]
  rfl
end P016

namespace P017
/- 2.2/2 · 41:18 · Obligations.Audit.BookRanks.once
Два платежа должника и внутреннее перечисление старшему
Сарбаш о взаиморасчётах кредиторов, арифметическая реконструкция.
Заёмщик 10, старший 20 по долгу 7, младшие 30 и 40 по долгам 8 и 9 в одной валюте. Начальные требования 30, 50, 40. От платежа младшему 30 обещано 15. Младший 40 получил 16, обещал 10, перечислил 3.
Поля фактов · paid:уплата 30;sent:переслал 30
Поля ведомости · senior:старший;lower:оба младших;pendingAmt:обещанный остаток;totalAmt:все требования
Разница платежей меняет общий остаток ровно один раз. Внутреннее перечисление меняет только распределение и обязательство переслать.
Даты и валюта общие. Лица, расходы и иные требования вне двух записей не включены. -/
def docketKey : String := "Два платежа должника и внутреннее перечисление старшему"

def inputs : List Input :=
  [hearing docketKey [20,8] 20 20 0,
   hearing docketKey [20,0] 20 20 0,
   hearing docketKey [20,15] 20 20 0,
   hearing docketKey [15,8] 20 20 0,
   hearing docketKey [50,8] 20 20 0,
   hearing docketKey [21,8] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let sent := ev.history.2.getD 1 0
  if h : 15 ≤ paid ∧ paid ≤ 50 ∧ sent ≤ 15 then
    let x : Row := ⟨50,paid,15,sent,h.2.1,h.1,h.2.2⟩
    let rs := [x,bankB]
    let u := combine 30 rs (by change 15+10 ≤ (30:Nat); decide)
    one [u.claims.senior,u.claims.junior,u.stillToForward,u.claims.total]
  else []

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let sent := ev.history.2.getD 1 0
  let rest := 104-paid
  let priority := 27-sent
  one [priority,rest-priority,22-sent,rest]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  match sheet with
  | [senior,lower,pendingAmt,totalAmt] =>
    senior+lower == totalAmt && totalAmt+paid+16 == 120 && pendingAmt ≤ senior
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[19,65,14,84]],[[27,57,22,84]],[[12,72,7,84]],[[19,70,14,89]],[[19,35,14,54]],[[19,64,14,83]]] := by
  rw [trial.replay checked]
  rfl

theorem everyLedger (face : Nat) (rs : List Row) (h : total Row.promised rs ≤ face) :
    (combine face rs h).claims.total + total Row.paid rs = face + total Row.opening rs :=
  once face rs _ (combine_exact face rs h)
end P017

namespace P018
/- 2.2/3 · 42:11 · Obligations.Audit.BookRanks.outsider
Запрос о запрете действий участнику очередности
Сарбаш, предел круга связанных лиц.
Заёмщик 10, старший 20 по долгу 7, младшие 30 и 40 по долгам 8 и 9 в одной валюте. Заявлены действия, направленные на нарушение договорённости. Должник соглашение не подписывал. 50 — третье лицо.
Поля фактов · actor:кто действует;notice:должник информирован;aim:цель нарушить соглашение
Поля ведомости · boundHere:связан;barred:действие запрещено;borrower:обязанность 10 по соглашению
Замена банка на должника устраняет запрет. Извещение не делает 10 участником. Без направленности запрет не возникает и для связанного банка.
Иное основание ответственности заёмщика не проверяется. -/
def docketKey : String := "Запрос о запрете действий участнику очередности"

def inputs : List Input :=
  [hearing docketKey [30,1,1] 20 20 0,
   hearing docketKey [10,1,1] 20 20 0,
   hearing docketKey [10,0,1] 20 20 0,
   hearing docketKey [20,1,1] 20 20 0,
   hearing docketKey [40,1,1] 20 20 0,
   hearing docketKey [30,1,0] 20 20 0,
   hearing docketKey [50,1,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let notice := ev.history.2.getD 1 0
  let aim := ev.history.2.getD 2 0
  let p := ledger bankA bankB 30 (on notice) false
  let member := fun n => n == p.senior || p.junior.any (fun j => j.holder == n)
  one [bit (member actor),bit (member actor && on aim),bit (member p.debtor)]

def separate (ev : Input) : Outcomes :=
  let actor := ev.history.2.getD 0 0
  let aim := ev.history.2.getD 2 0
  if actor == 10 || actor == 50 then one [0,0,0] else one [1,aim,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let actor := ev.history.2.getD 0 0
  match sheet with
  | [boundHere,barred,borrower] =>
    barred ≤ boundHere && borrower == 0 && (actor != 10 || boundHere == 0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0]],[[0,0,0]],[[0,0,0]],[[1,1,0]],[[1,1,0]],[[1,0,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem independentOfNotice (v : Bool) : ¬ bound (ledger bankA bankB 30 v false) 10 :=
  outsider _ (validScope _ _ _ _)
end P018

end Obligations.Audit.Trial272.Ranks
