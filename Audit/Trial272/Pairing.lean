import Audit.Trial272.Kernel
import Audit.BookPairReport
import Audit.BookPairSingle
import Audit.BookPairTests

namespace Obligations.Audit.Trial272.Pairing
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open IndependentGuarantee IndependentGuarantee.Cession

namespace P131
/- 3.16/1 · 180:37 · Obligations.Audit.BookPair.transfer
Банк выдал «г» в пользу фонда по требованию из поставки. Передача от фонда лицу Б назначена на второй момент дня 14. Проверяется связь бенефициара с движением долга · Одна передача при согласии банка
Сарбаш, совместность с основной уступкой и разрешение бенефициару. Условие о разрешении действует как отлагательное в этом примере.
Оговорка 0 запрещает, 1 требует согласия, 2 позволяет без него. Согласие относится к этой сделке и получено в указанный момент дня 14. В журнале основной уступки возможен другой приобретатель.
Поля фактов · clause:оговорка;assent:момент согласия;transferAt:момент основной;toB:по основной к Б;key:именно эта гарантия
Поля ведомости · reason:1 переход 2 согласие 3 изолированно 4 запрет 5 чужая;holder:0 фонд 1 Б
Полученное к сделке согласие допускает переход только вместе с основной уступкой тому же лицу. При свободном режиме позднее согласие ничего не меняет.
Для безусловной сделки без обязательного согласия последствия отдельно оспоримы в модели. Этим примером они не определяются. -/
def docketKey : String := "Банк выдал «г» в пользу фонда по требованию из поставки. Передача от фонда лицу Б назначена на второй момент дня 14. Проверяется связь бенефициара с движением долга · Одна передача при согласии банка"

def inputs : List Input :=
  [hearing docketKey [1,2,2,1,1] 14 14 0,
   hearing docketKey [1,3,2,1,1] 14 14 0,
   hearing docketKey [1,1,2,1,1] 14 14 0,
   hearing docketKey [1,2,1,1,1] 14 14 0,
   hearing docketKey [1,2,2,0,1] 14 14 0,
   hearing docketKey [0,2,2,1,1] 14 14 0,
   hearing docketKey [2,3,2,1,1] 14 14 0,
   hearing docketKey [1,2,2,1,0] 14 14 0]

def actual (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let assent := ev.history.2.getD 1 0
  let transferAt := ev.history.2.getD 2 0
  let toB := ev.history.2.getD 3 0
  let key := ev.history.2.getD 4 0
  let a : Consent String String := ⟨"г","1","банк","фонд","Б",⟨14,assent⟩⟩
  let d := {BookPair.ab with consent := some a,conditionalOnPermission := true,instrument := if on key then "г" else "иное"}
  let m := {BookPair.move "фонд" (if on toB then "Б" else "В") with effective := ⟨14,transferAt⟩}
  let c : AssignmentClause := if clause==1 then .withConsent else if clause==2 then .withoutConsent else .prohibited
  match d.assess {BookPair.g with assignment := c} c "фонд" (BookPair.history [m]) ⟨14,2⟩ with
  | .ok s =>
    let k := match s with
      | .transferred => 1
      | .needsConsent => 2
      | .isolated => 3
      | .noClause => 4
      | .differentInstrument => 5
      | _ => 9
    one [k,bit (s == .transferred)]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let clause := ev.history.2.getD 0 0
  let assent := ev.history.2.getD 1 0
  let transferAt := ev.history.2.getD 2 0
  let toB := ev.history.2.getD 3 0
  let key := ev.history.2.getD 4 0
  let why := if key==0 then 5 else if transferAt<2 || toB==0 then 3 else if clause==0 then 4 else if clause==1 && assent>2 then 2 else 1
  one [why,bit (why==1)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let transferAt := ev.history.2.getD 2 0
  let toB := ev.history.2.getD 3 0
  let key := ev.history.2.getD 4 0
  match sheet with
  | [reason,holder] =>
    holder==bit (reason==1) && (holder==0 || (transferAt==2 && toB*key==1))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,2,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1]],[[2,0]],[[1,1]],[[3,0]],[[3,0]],[[4,0]],[[1,1]],[[5,0]]] := by
  rw [trial.replay checked]
  rfl
end P131

namespace P132
/- 3.16/2 · 182:9 · Obligations.Audit.BookPair.confirm
Банк выдал «г» в пользу фонда по требованию из поставки. Передача от фонда лицу Б назначена на второй момент дня 14. Проверяется связь бенефициара с движением долга · Цепочка фонд→Б→фонд→Б в один момент
Реконструкция последовательной проверки. Требование об отдельной паре для каждого шага усиливает локальный критерий.
Передачи без согласия допустимы по тексту. События одного времени упорядочены подтверждённой последовательностью. Числа задают длины двух журналов. Полный оборот — два перехода.
Поля фактов · moves:основных;deals:по гарантии;order:есть доказательство порядка
Поля ведомости · passed:локально всё прошло;status:1 подтверждено 2 нет пары 3 отказ 4 неверный порядок;party:0 фонд 1 Б 2 не установлен
Две основные уступки подтверждают первые два шага. Третий локально проходит, но требует ещё одной основной уступки. Неподтверждённая последовательность маркируется отдельно.
Локальное подтверждение не является выводом о последнем бенефициаре. На неполной цепочке его не присваиваем. -/
def docketKey : String := "Банк выдал «г» в пользу фонда по требованию из поставки. Передача от фонда лицу Б назначена на второй момент дня 14. Проверяется связь бенефициара с движением долга · Цепочка фонд→Б→фонд→Б в один момент"

def inputs : List Input :=
  [hearing docketKey [2,2,1] 14 14 0,
   hearing docketKey [2,3,1] 14 14 0,
   hearing docketKey [3,3,1] 14 14 0,
   hearing docketKey [1,2,1] 14 14 0,
   hearing docketKey [1,1,1] 14 14 0,
   hearing docketKey [2,2,0] 14 14 0,
   hearing docketKey [0,1,1] 14 14 0]

def actual (ev : Input) : Outcomes :=
  let moves := ev.history.2.getD 0 0
  let deals := ev.history.2.getD 1 0
  let order := ev.history.2.getD 2 0
  let ab := BookPair.move "фонд" "Б"
  let ba := BookPair.move "Б" "фонд"
  let raw := BookPair.history ([ab,ba,ab].take moves)
  let h := if on order then raw else {raw with immediate := []}
  let ds := [BookPair.ab,BookPair.ba,BookPair.again].take deals
  let each := BookPair.passed BookPair.g .withoutConsent ⟨14,2⟩ h "фонд" ds
  match BookPair.report BookPair.g .withoutConsent ⟨14,2⟩ h "фонд" ds with
  | .ok .confirmed => one [bit each,1,deals%2]
  | .ok .noOrderedPairing => one [bit each,2,2]
  | .ok (.refused ..) => one [bit each,3,2]
  | .error .inconsistentMainHistory => one [bit each,4,2]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let moves := ev.history.2.getD 0 0
  let deals := ev.history.2.getD 1 0
  let order := ev.history.2.getD 2 0
  if order==0 && moves>1 then one [0,4,2] else
  if moves<min deals 2 then one [0,3,2] else
  if deals>moves then one [1,2,2] else one [1,1,deals%2]

def balance (ev : Input) (sheet : Record) : Bool :=
  let moves := ev.history.2.getD 0 0
  let deals := ev.history.2.getD 1 0
  match sheet with
  | [passed,status,party] =>
    (status !=1 || (passed==1 && deals≤moves)) && (party==2 || status==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,1,0]],[[1,2,2]],[[1,1,1]],[[0,3,2]],[[1,1,1]],[[0,4,2]],[[0,3,2]]] := by
  rw [trial.replay checked]
  rfl

theorem reused :
    BookPair.passed BookPair.g .withoutConsent ⟨14,2⟩ BookPair.loop "фонд" [BookPair.ab,BookPair.ba,BookPair.again] = true ∧
    BookPair.report BookPair.g .withoutConsent ⟨14,2⟩ BookPair.loop "фонд" [BookPair.ab,BookPair.ba,BookPair.again] = .ok .noOrderedPairing := ⟨rfl,rfl⟩
end P132

end Obligations.Audit.Trial272.Pairing
