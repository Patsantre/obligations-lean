import Audit.Trial272.Kernel
import Audit.BookAccessoryBasis
import Audit.BookAccessoryPool

namespace Obligations.Audit.Trial272.Backing
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Security
def contract (pre : Nat) : Installments Nat Nat :=
  ⟨7,10,20,1,100,[⟨5,40⟩,⟨10,60⟩],rfl,[⟨4,pre⟩]⟩
def report (p : Position Nat Nat) (i : Instrument Nat) : Outcomes :=
  let (kind,amt) := match i.backing p with
    | .absent => (0,0)
    | .accessory .contract x => (1,x)
    | .accessory .restitution x => (2,x)
    | .independentTerms => (3,0)
  one [p.balance,p.due,kind,amt]
def method : Nat → Method
  | 1 => .pledge
  | 2 => .retention
  | 3 => .surety
  | 4 => .securityPayment
  | 5 => .earnest
  | 6 => .penalty
  | _ => .independentGuarantee

namespace P083
/- 3.1/1 · 120:29 · Obligations.Audit.BookAccessory.collateral
Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Что охвачено инструментом для долга 7
Сарбаш, акцессорность. Классификация действующих инструментов фиксирована прежней моделью.
Уплачено 20. Типы 1 залог, 2 удержание, 3 поручительство, 4 обеспечительный платёж, 5 задаток, 6 неустойка, 7 независимая гарантия. Лимит охвата не равен подлежащей выплате санкции.
Поля фактов · methodId:способ;ref:номер долга;cap:лимит
Поля ведомости · outstanding:остаток;due:созрело;kind:0 отсутствует 1 договор 2 реституция 3 самостоятельные условия;amt:охвачено основного
Только совпадающий долг покрывается в пределах лимита и остатка. Независимая гарантия выделяется даже при тех же сторонах.
Речь о пределе основной суммы. Факт нарушения и требования к платёжному документу проверяются отдельно. -/
def docketKey : String := "Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Что охвачено инструментом для долга 7"

def inputs : List Input :=
  [hearing docketKey [1,7,60] 20 20 0,
   hearing docketKey [1,8,60] 20 20 0,
   hearing docketKey [1,7,100] 20 20 0,
   hearing docketKey [1,7,0] 20 20 0,
   hearing docketKey [2,7,60] 20 20 0,
   hearing docketKey [3,7,60] 20 20 0,
   hearing docketKey [4,7,60] 20 20 0,
   hearing docketKey [5,7,60] 20 20 0,
   hearing docketKey [6,7,60] 20 20 0,
   hearing docketKey [7,7,60] 20 20 0,
   hearing docketKey [7,8,60] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let methodId := ev.history.2.getD 0 0
  let ref := ev.history.2.getD 1 0
  let cap := ev.history.2.getD 2 0
  report ((contract 20).position ev.cut.day) ⟨ref,method methodId,true,some cap,false,true⟩

def separate (ev : Input) : Outcomes :=
  let methodId := ev.history.2.getD 0 0
  let ref := ev.history.2.getD 1 0
  let cap := ev.history.2.getD 2 0
  if ref != 7 then one [80,80,0,0] else if methodId == 7 then one [80,80,3,0]
  else one [80,80,bit (cap>0),min cap 80]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [outstanding,due,kind,amt] =>
    due≤outstanding && amt≤outstanding && ((kind==1 || kind==2) == decide (amt>0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[80,80,1,60]],[[80,80,0,0]],[[80,80,1,80]],[[80,80,0,0]],[[80,80,1,60]],[[80,80,1,60]],[[80,80,1,60]],[[80,80,1,60]],[[80,80,1,60]],[[80,80,3,0]],[[80,80,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P083

namespace P084
/- 3.1/2 · 121:39 · Obligations.Audit.BookAccessory.invalid
Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Влияет ли дефект залога на цену основного требования
Сарбаш, самостоятельность основного долга при недействительном обеспечении.
Уплачено 20. Ипотека на 60, иные условия действительны. Необходимость нотариальной формы установлена внешней квалификацией.
Поля фактов · written:письменно;need:нужен нотариус;notary:удостоверено;cut:дата
Поля ведомости · valid:действует;cap:доступно;due:созрело;gap:не покрыто из созревшего
При нарушении формы доступная сумма падает до нуля, долг сохраняется. До второго срока надлежащая ипотека покрывает лишь созревшие 20.
Доступный объём не является оценкой рыночной стоимости предмета. -/
def docketKey : String := "Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Влияет ли дефект залога на цену основного требования"

def inputs : List Input :=
  [hearing docketKey [1,1,0] 10 20 0,
   hearing docketKey [1,1,1] 10 20 0,
   hearing docketKey [1,0,0] 10 20 0,
   hearing docketKey [0,0,0] 10 20 0,
   hearing docketKey [1,1,1] 5 20 0,
   hearing docketKey [1,1,0] 5 20 0]

def actual (ev : Input) : Outcomes :=
  let written := ev.history.2.getD 0 0
  let need := ev.history.2.getD 1 0
  let notary := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let p := (contract 20).position cut
  let ok := mortgageForm (on written) (on need) (on notary)
  let i : Instrument Nat := ⟨7,.pledge,ok,some 60,false,true⟩
  let x := BookAccessory.capacity p i
  one [bit ok,x,p.due,p.due-x]

def separate (ev : Input) : Outcomes :=
  let written := ev.history.2.getD 0 0
  let need := ev.history.2.getD 1 0
  let notary := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let yes := written*bit (need==0 || notary==1)
  let n := if cut < 10 then 20 else 80
  one [yes,yes*min n 60,n,n-yes*min n 60]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [valid,cap,due,gap] =>
    cap+gap == due && cap ≤ 60*valid && (due==20 || due==80)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,80,80]],[[1,60,80,20]],[[1,60,80,20]],[[0,0,80,80]],[[1,20,20,0]],[[0,0,20,20]]] := by
  rw [trial.replay checked]
  rfl
end P084

namespace P085
/- 3.1/3 · 122:42 · Obligations.Audit.BookAccessory.restitution
Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Неустойка и поручительство при возврате полученного
Сарбаш об обеспечении реституции. Используется самостоятельный срок возврата.
Возвращено 20. После недействительности возврат к дню 8. Для неустойки особая оговорка о реституции, для поручительства согласованный лимит 60.
Поля фактов · penalty:1 неустойка 0 поручительство;returnTerm:оговорка;invalid:основной недействителен;cut:дата
Поля ведомости · outstanding:остаток;due:созрело;kind:0 отсутствует 1 договор 2 реституция 3 самостоятельные условия;amt:охвачено основного
Объём к возврату сохраняется, срок расчёта меняется. До него покрытие уже может существовать. Оговорка существенна только для неустойки при реституции.
Проверяется основание покрытия, не размер уже возникшей неустойки. -/
def docketKey : String := "Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Неустойка и поручительство при возврате полученного"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 8 20 0,
   hearing docketKey [1,0,1] 8 20 0,
   hearing docketKey [0,0,1] 8 20 0,
   hearing docketKey [1,0,0] 8 20 0,
   hearing docketKey [1,1,1] 7 20 0,
   hearing docketKey [0,0,1] 7 20 0,
   hearing docketKey [1,1,0] 8 20 0]

def actual (ev : Input) : Outcomes :=
  let penalty := ev.history.2.getD 0 0
  let returnTerm := ev.history.2.getD 1 0
  let invalid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let status : LoanStatus := if on invalid then .invalid (.fixed ⟨8,8,by decide⟩) else .binding
  let p := loanPosition (contract 20) status {} cut
  report p ⟨7,if on penalty then .penalty else .surety,true,some 60,on returnTerm,true⟩

def separate (ev : Input) : Outcomes :=
  let penalty := ev.history.2.getD 0 0
  let returnTerm := ev.history.2.getD 1 0
  let invalid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let k := if invalid==0 then 1 else if penalty == 1 && returnTerm==0 then 0 else 2
  one [80,if invalid==0 then 20 else 80*bit (cut≥8),k,60*bit (k>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [outstanding,due,kind,amt] =>
    due≤outstanding && amt≤outstanding && ((kind==1 || kind==2) == decide (amt>0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[80,80,2,60]],[[80,80,0,0]],[[80,80,2,60]],[[80,20,1,60]],[[80,0,2,60]],[[80,0,2,60]],[[80,20,1,60]]] := by
  rw [trial.replay checked]
  rfl
end P085

namespace P086
/- 3.1/4 · 124:21 · Obligations.Audit.BookAccessory.closed
Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Полное погашение займа и независимая гарантия
Сарбаш, нулевая акцессорная сумма и отдельное рассмотрение гарантии.
Обеспечение 7 действует, если привязано к этому долгу и не имеет собственного порока. Гарантийный платёж не предполагается.
Поля фактов · pre:уплачено;guarantee:независимая;effective:исправна;ref:долг
Поля ведомости · outstanding:остаток;due:созрело;kind:0 отсутствует 1 договор 2 реституция 3 самостоятельные условия;amt:охвачено основного
При полном погашении поручительство перестаёт охватывать основную сумму. Для гарантии остаётся проверка собственных условий. Чужая или дефектная гарантия здесь не учитывается.
Код 3 не устанавливает обязанности гаранта платить. -/
def docketKey : String := "Заём 7 от 20 к 10. Получено 100 в день 1, сроки возврата 40 в день 5 и 60 в день 10, единственная выплата в день 4. Долг 8 посторонний · Полное погашение займа и независимая гарантия"

def inputs : List Input :=
  [hearing docketKey [100,1,1,7] 20 20 0,
   hearing docketKey [100,0,1,7] 20 20 0,
   hearing docketKey [99,0,1,7] 20 20 0,
   hearing docketKey [80,0,1,7] 20 20 0,
   hearing docketKey [80,1,1,7] 20 20 0,
   hearing docketKey [99,1,1,7] 20 20 0,
   hearing docketKey [100,1,0,7] 20 20 0,
   hearing docketKey [100,1,1,8] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let pre := ev.history.2.getD 0 0
  let guarantee := ev.history.2.getD 1 0
  let effective := ev.history.2.getD 2 0
  let ref := ev.history.2.getD 3 0
  report ((contract pre).position ev.cut.day) ⟨ref,if on guarantee then .independentGuarantee else .surety,on effective,none,false,true⟩

def separate (ev : Input) : Outcomes :=
  let pre := ev.history.2.getD 0 0
  let guarantee := ev.history.2.getD 1 0
  let effective := ev.history.2.getD 2 0
  let ref := ev.history.2.getD 3 0
  let n := 100-pre
  if effective==0 || ref != 7 then one [n,n,0,0] else if guarantee==1 then one [n,n,3,0] else one [n,n,bit (n>0),n]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [outstanding,due,kind,amt] =>
    due≤outstanding && amt≤outstanding && ((kind==1 || kind==2) == decide (amt>0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,3,0]],[[0,0,0,0]],[[1,1,1,1]],[[20,20,1,20]],[[20,20,3,0]],[[1,1,3,0]],[[0,0,0,0]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P086

end Obligations.Audit.Trial272.Backing
