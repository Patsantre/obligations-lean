import Audit.Trial272.Kernel
import Audit.BookPartiesBenefits
import Audit.BookPartiesMutual
import Audit.BookPartiesUnknown

namespace Obligations.Audit.Trial272.Persons
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open BookParties

def inquiry {A : Type} [DecidableEq A] (o : Obligation Nat A) (c d : Nat) (x : Content A) :=
  o.debtor == d && o.creditor == c && o.content == x

namespace P007
/- 1.3/1 · 24:6 · Obligations.Audit.BookParties.ambiguity_exact
Долг 10 в 60, возможные кредиторы 20 и 30, внесение нотариусу
Сарбаш, неопределённость при известном долге. Для очевидности использован критерий различия доказанных версий.
Есть первая версия 20. Вторая запись содержит известную или спорную кандидатуру. Препятствие к исполнению оценивается отдельно. Один кредитор в каждой версии. Проверяется только путь депозита из-за неопределённости.
Поля фактов · second:вторая запись;blocked:препятствие
Поля ведомости · owner:кредитор версии;knownOwner:однозначен;notary:доступен депозит;amount:можно внести
Две разные версии исключают единственного адресата. Препятствие меняет путь исполнения для обеих версий одинаково. Дублирование имени спора не образует.
Само перечисление и освобождение должника не моделируются. -/
def docketKey : String := "Долг 10 в 60, возможные кредиторы 20 и 30, внесение нотариусу"

def inputs : List Input :=
  [hearing docketKey [30,1] 20 20 0,
   hearing docketKey [20,1] 20 20 0,
   hearing docketKey [30,0] 20 20 0,
   hearing docketKey [20,0] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let second := ev.history.2.getD 0 0
  let blocked := ev.history.2.getD 1 0
  let candidates := [20,second].eraseDups
  let oneOnly := candidates.length == 1
  let pay := decide (deposit (on blocked) (!oneOnly) = .ordinaryDeposit)
  candidates.map (fun c => [c,bit oneOnly,bit pay,60*bit pay])

def separate (ev : Input) : Outcomes :=
  let second := ev.history.2.getD 0 0
  let blocked := ev.history.2.getD 1 0
  if second == 20 then one [20,1,0,0]
  else [[20,0,blocked,60*blocked],[second,0,blocked,60*blocked]]

def balance (ev : Input) (sheet : Record) : Bool :=
  let second := ev.history.2.getD 0 0
  let blocked := ev.history.2.getD 1 0
  match sheet with
  | [owner,knownOwner,notary,amount] =>
    (owner == 20 || owner == second) && knownOwner+notary ≤ 1 && amount == 60*notary && notary ≤ blocked
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[20,0,1,60],[30,0,1,60]],[[20,1,0,0]],[[20,0,0,0],[30,0,0,0]],[[20,1,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem ambiguity (q : Nat) (ne : q ≠ 10) :
    disputed (fun c => c = 20 ∨ c = q) ↔
    ¬∃ p, certain 10 (.perform (60 : Nat)) (fun c => c = 20 ∨ c = q) p := by
  apply ambiguity_exact
  · exact ⟨20, Or.inl rfl⟩
  · rintro c (rfl|rfl) <;> omega
end P007

namespace P008
/- 1.3/2 · 26:6 · Obligations.Audit.BookParties.purchase_exact
Продавец 10, покупатель 20, товар 7, цена 80
Сарбаш, две главные обязанности в одной продаже.
Оба долга сохраняются. Код 0 — передача вещи, 1 уплата цены. Проверяется предъявленная пара и предмет. Для контроля отдельно выдаётся надлежащая пара.
Поля фактов · ask:истец;against:ответчик;kind:требование;arg:вещь или сумма
Поля ведомости · yes:запрос надлежащий;holder:носитель права;debtor:должник;award:сумма по верному денежному запросу
При смене предмета стороны меняются местами. Чужая вещь и неправильная цена оставляют запрос без подтверждения.
Не рассматриваются взаимное приостановление и фактическая передача. -/
def docketKey : String := "Продавец 10, покупатель 20, товар 7, цена 80"

def inputs : List Input :=
  [hearing docketKey [20,10,0,7] 20 20 0,
   hearing docketKey [10,10,0,7] 20 20 0,
   hearing docketKey [10,20,0,7] 20 20 0,
   hearing docketKey [10,20,1,7] 20 20 0,
   hearing docketKey [10,20,1,80] 20 20 0,
   hearing docketKey [20,20,1,80] 20 20 0,
   hearing docketKey [20,10,0,8] 20 20 0,
   hearing docketKey [20,30,0,7] 20 20 0,
   hearing docketKey [10,30,1,80] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let ask := ev.history.2.getD 0 0
  let against := ev.history.2.getD 1 0
  let kind := ev.history.2.getD 2 0
  let arg := ev.history.2.getD 3 0
  let s : Sale Nat Nat := ⟨10,20,7,80⟩
  let r := purchase s (by decide)
  let o := r.duty (if on kind then .customer else .provider)
  let q : SaleAct Nat := if on kind then .pay arg else .transferOwnership arg
  let ok := inquiry o ask against (.perform q)
  one [bit ok,o.creditor,o.debtor,if ok && on kind then arg else 0]

def separate (ev : Input) : Outcomes :=
  let ask := ev.history.2.getD 0 0
  let against := ev.history.2.getD 1 0
  let kind := ev.history.2.getD 2 0
  let arg := ev.history.2.getD 3 0
  if kind == 0 then one [bit (ask==20 && against==10 && arg==7),20,10,0]
  else
    let good := bit (ask==10 && against==20 && arg==80)
    one [good,10,20,80*good]

def balance (ev : Input) (sheet : Record) : Bool :=
  let kind := ev.history.2.getD 2 0
  match sheet with
  | [yes,holder,debtor,award] =>
    holder+debtor == 30 && holder != debtor && award == yes * kind * 80
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,20,10,0]],[[0,20,10,0]],[[0,20,10,0]],[[0,10,20,0]],[[1,10,20,80]],[[0,10,20,0]],[[0,20,10,0]],[[0,20,10,0]],[[0,10,20,0]]] := by
  rw [trial.replay checked]
  rfl
end P008

namespace P009
/- 1.3/3 · 27:38 · Obligations.Audit.BookParties.named_surety
Обещание 10 перед 20 предоставить поручителя 30
Сарбаш, упоминание поручителя в обещании должника.
Единственная сделка между 10 и 20. Запрашивается получение поручительства от указанного лица. Самостоятельного обязательства 30 нет.
Поля фактов · named:упомянут;against:ответчик;wanted:чьё поручительство нужно
Поля ведомости · entitled:запрос обоснован;addressee:кому адресовано требование;third:самостоятельная обязанность названного
Кредитор вправе обратиться к обещавшему за указанным поручительством. Прямой запрос к названному третьему лицу не проходит.
Позднейшее собственное волеизъявление поручителя требует отдельной истории. -/
def docketKey : String := "Обещание 10 перед 20 предоставить поручителя 30"

def inputs : List Input :=
  [hearing docketKey [30,10,30] 20 20 0,
   hearing docketKey [30,30,30] 20 20 0,
   hearing docketKey [30,10,40] 20 20 0,
   hearing docketKey [40,10,30] 20 20 0,
   hearing docketKey [40,10,40] 20 20 0,
   hearing docketKey [40,40,40] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let named := ev.history.2.getD 0 0
  let against := ev.history.2.getD 1 0
  let wanted := ev.history.2.getD 2 0
  let o := (promise 10 20 named (by decide) (fun n => n)).duty ()
  let holder := o.debtor
  let good := inquiry o 20 against (.perform wanted)
  one [bit good,if good then holder else 0,bit (holder == named)]

def separate (ev : Input) : Outcomes :=
  let named := ev.history.2.getD 0 0
  let against := ev.history.2.getD 1 0
  let wanted := ev.history.2.getD 2 0
  if against != 10 || named != wanted then one [0,0,0] else one [1,10,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let named := ev.history.2.getD 0 0
  let against := ev.history.2.getD 1 0
  match sheet with
  | [entitled,addressee,third] =>
    third == 0 && addressee == 10*entitled && (entitled == 0 || against != named)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,10,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[1,10,0]],[[0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem protectedThird (c d : Nat) (x : Content Nat) (ne : d ≠ 10) :
    ¬ right (promise 10 20 d (by decide) (fun n => n)) ⟨c,d,x⟩ :=
  (named_surety 10 20 d (by decide) ne (fun n => n)).2 c x
end P009

end Obligations.Audit.Trial272.Persons
