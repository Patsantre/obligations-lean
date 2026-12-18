import Audit.Trial272.Kernel
import Audit.BookJointBasisFacts
import Audit.BookJointBasisTests
import Audit.BookMatrixModel

namespace Obligations.Audit.Trial272.Fractions
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PluralObligation BookJointBasis
def exposureD (g : Grounds) :=
  match debtorExposure g 2 100 (some (Division.equal 2 50)) with
  | some e => (Account.start e).claimAmount 0
  | none => 0
def exposureC (g : Grounds) :=
  match creditorExposure g 2 100 (some (Division.equal 2 50)) with
  | some e => (Account.start e).claimAmount 0
  | none => 0

namespace P057
/- 2.18/§ · 89:23 · Obligations.Audit.BookMatrix.witness_iff
Два должника и два кредитора по одному долевому долгу 5
Сарбаш о долевом режиме. Матричное распределение и целые единицы в реконструкции.
Должники 10 и 11 с долями 3 и 2, кредиторы 20 и 21 с долями 2 и 3. Известны платежи по диагонали. Оставшиеся четыре суммы задаются совместно. Исчерпаны все значения обоих платежей 0–2.
Поля фактов · x:уплата 10 в пользу 20;y:уплата 11 в пользу 21
Поля ведомости · a:10 к 20;b:10 к 21;c:11 к 20;d:11 к 21;rest:всего
При отсутствии платежей возможны три целые матрицы. После уплаты 2 первому кредитору его столбец нулевой. Каждая версия сохраняет все четыре итога.
При заданных итогах конкретная пара не всегда определена. Версии не складываются. -/
def docketKey : String := "Два должника и два кредитора по одному долевому долгу 5"

def inputs : List Input :=
  [hearing docketKey [0,0] 20 20 0,
   hearing docketKey [0,1] 20 20 0,
   hearing docketKey [0,2] 20 20 0,
   hearing docketKey [1,0] 20 20 0,
   hearing docketKey [1,1] 20 20 0,
   hearing docketKey [1,2] 20 20 0,
   hearing docketKey [2,0] 20 20 0,
   hearing docketKey [2,1] 20 20 0,
   hearing docketKey [2,2] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let x := ev.history.2.getD 0 0
  let y := ev.history.2.getD 1 0
  let m : BookMatrix.Data 2 2 := ⟨fun i => if i == 0 then 3 else 2,fun j => if j == 0 then 2 else 3,fun i j => if i != j then 0 else if i == 0 then x else y⟩
  let l := BookMatrix.lower m 0 0
  let u := BookMatrix.upper m 0 0
  let r := BookMatrix.rows m
  let c := BookMatrix.cols m
  (List.range (u+1-l)).map fun k =>
    let a := l+k
    [a,r 0-a,c 0-a,r 1-(c 0-a),r 0+r 1]

def separate (ev : Input) : Outcomes :=
  let x := ev.history.2.getD 0 0
  let y := ev.history.2.getD 1 0
  ((List.range 3).filter (fun a => x+a ≤ 2 && y ≤ x+a)).map (fun a => [a,3-x-a,2-x-a,x+a-y,5-x-y])

def balance (ev : Input) (sheet : Record) : Bool :=
  let x := ev.history.2.getD 0 0
  let y := ev.history.2.getD 1 0
  match sheet with
  | [a,b,c,d,rest] =>
    a+b+x==3 && c+d+y==2 && a+c+x==2 && b+d+y==3 && a+b+c+d==rest
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,3,2,0,5],[1,2,1,1,5],[2,1,0,2,5]],[[1,2,1,0,4],[2,1,0,1,4]],[[2,1,0,0,3]],[[0,2,1,1,4],[1,1,0,2,4]],[[0,2,1,0,3],[1,1,0,1,3]],[[1,1,0,0,2]],[[0,1,0,2,3]],[[0,1,0,1,2]],[[0,1,0,0,1]]] := by
  rw [trial.replay checked]
  rfl

theorem originalFamily : Consistency.JointlyRealizable (BookMatrix.model (n:=2) (m:=2)) :=
  BookMatrix.joint
end P057

namespace P058
/- 2.19/1 · 91:32 · Obligations.Audit.BookJointBasis.bases
Объём требования 20 к должнику 10 из двух
Сарбаш, самостоятельные основания солидарности и предпринимательская презумпция.
Общая оценка 100, два должника 10 и 11. При долевом режиме по 50. Для неделимого предмета 100 обозначает полное исполнение, без деления в натуре. Истребовано 80 для проверки денежного предела только при делимости.
Поля фактов · law:закон;term:оговорка;whole:неделимость;tradeFlag:бизнес;excepted:исключение
Поля ведомости · joint:солидарность;exposed:общий предел;mayAsk:допустим запрос 80
Исключение снимает предпринимательское основание. При самостоятельной оговорке или законе полный предел остаётся.
Нет вывода о конкретном долге по неделимой вещи в денежных единицах. Ни одна проверка не умножает общее требование. -/
def docketKey : String := "Объём требования 20 к должнику 10 из двух"

def inputs : List Input :=
  [hearing docketKey [1,0,0,0,0] 20 20 0,
   hearing docketKey [0,0,0,0,0] 20 20 0,
   hearing docketKey [0,1,0,0,0] 20 20 0,
   hearing docketKey [0,0,1,0,0] 20 20 0,
   hearing docketKey [0,0,0,1,0] 20 20 0,
   hearing docketKey [0,0,0,1,1] 20 20 0,
   hearing docketKey [1,0,0,1,1] 20 20 0,
   hearing docketKey [0,1,0,1,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let term := ev.history.2.getD 1 0
  let whole := ev.history.2.getD 2 0
  let tradeFlag := ev.history.2.getD 3 0
  let excepted := ev.history.2.getD 4 0
  let g := grounds (on whole) ⟨on law,on term,on tradeFlag,on excepted⟩
  let n := exposureD g
  one [bit (choose g.regime),n,bit (!on whole && n ≥ 80)]

def separate (ev : Input) : Outcomes :=
  let law := ev.history.2.getD 0 0
  let term := ev.history.2.getD 1 0
  let whole := ev.history.2.getD 2 0
  let tradeFlag := ev.history.2.getD 3 0
  let excepted := ev.history.2.getD 4 0
  let yes := bit (law+term+whole+tradeFlag*(1-excepted)>0)
  one [yes,50+50*yes,yes*(1-whole)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let whole := ev.history.2.getD 2 0
  match sheet with
  | [joint,exposed,mayAsk] =>
    exposed==50*(1+joint) && mayAsk≤joint && mayAsk*whole==0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,100,1]],[[0,50,0]],[[1,100,1]],[[1,100,0]],[[1,100,1]],[[0,50,0]],[[1,100,1]],[[1,100,1]]] := by
  rw [trial.replay checked]
  rfl
end P058

namespace P059
/- 2.19/2 · 93:13 · Obligations.Audit.BookJointBasis.exception_scope
Исключение на стороне должников или кредиторов
Сарбаш о пределах презумпции. Раздельная проверка сторон в модели.
Долг 100, две стороны по два участника. При отсутствии солидарности доли равные. Измеряются отдельно предел всей стороны против 10 и предел 20 против всей стороны, без вывода о конкретной паре. 2 означает неизвестное исключение.
Поля фактов · left:исключение должников;right:исключение кредиторов
Поля ведомости · d:предел против 10;c:предел для 20;sum:общее
При исключении только у должников каждый отвечает до 50, а каждый кредитор может требовать 100 от должников совместно. Неизвестное исключение сохраняет предел кредитора.
Два предела относятся к разным вопросам. Распределение по парам из них не следует автоматически. -/
def docketKey : String := "Исключение на стороне должников или кредиторов"

def inputs : List Input :=
  [hearing docketKey [1,0] 20 20 0,
   hearing docketKey [0,0] 20 20 0,
   hearing docketKey [1,1] 20 20 0,
   hearing docketKey [0,1] 20 20 0,
   hearing docketKey [2,0] 20 20 0,
   hearing docketKey [2,1] 20 20 0]

def actual (ev : Input) : Outcomes :=
  let left := ev.history.2.getD 0 0
  let right := ev.history.2.getD 1 0
  let mk := fun x b => grounds false (expand (trade (if x == 2 then none else some (on x))) b)
  let options := if left == 2 then [false,true] else [false]
  options.map (fun b => [exposureD (mk left b),exposureC (mk right b),100])

def separate (ev : Input) : Outcomes :=
  let left := ev.history.2.getD 0 0
  let right := ev.history.2.getD 1 0
  let x := if right == 1 then 50 else 100
  if left == 2 then [[50,x,100],[100,x,100]] else one [100-50*left,x,100]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [d,c,sum] =>
    d ≤ sum && c ≤ sum && sum==100 && d≥50 && c≥50
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[50,100,100]],[[100,100,100]],[[50,50,100]],[[100,50,100]],[[50,100,100],[100,100,100]],[[50,50,100],[100,50,100]]] := by
  rw [trial.replay checked]
  rfl

theorem sides (a b : Regime) :
    possible ⟨some false,trade (some true),trade (some false)⟩ a b ↔
      a = .several ∧ b = .solidary := exception_scope a b
end P059

end Obligations.Audit.Trial272.Fractions
