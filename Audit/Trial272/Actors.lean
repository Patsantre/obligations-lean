import Audit.Trial272.Kernel
import Audit.BookDelegateTests
import Audit.BookStaffTests

namespace Obligations.Audit.Trial272.Actors
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open PerformanceActors BookStaff
def information (n : Nat) := if n==2 then none else some (on n)
def suit (a : PerformanceActors.Conduct Nat Nat) (who : Nat) :=
  let r := {claim with debtor := who}
  let yes := evidence (some true)
  let no := evidence (some false)
  let c : Responsibility.Case Nat Nat := {ref := r, factsAt := fun _ => {wrongful := yes,inBusiness := no,care := ⟨no,no⟩}}
  let f : Damages.File Nat Nat := {ref := r,market := {place := 1,currency := 2},completeThrough := time,heads := [⟨6,time,yes,.actual (.established 40 time)⟩]}
  match awardAgainst claim [a] c f time time (fun _ n => n) with
  | .ok z => z.damages
  | .error (.factNeeded _) => 0
  | _ => 999
def effects (a : PerformanceActors.Conduct Nat Nat) :=
  let x := match a.resolve time time with
    | .ok (some c) => c.claim.debtor | .ok none => 0 | .error (.factNeeded n) => n | _ => 999
  one [x,suit a 10,suit a 30]

namespace P236
/- 5.11/§ · 291:10 · Obligations.Audit.BookStaff.classified
Договор 0, долг 1, нарушение 2 дня 5, кредитор 20, должник 10, непосредственный исполнитель 30. Доказана одна потеря 40. По каждому адресу отдельно запрошено взыскание. Вход 2 означает неполные сведения. · Действие при исполнении работником
Сарбаш об отнесении поведения работника к должнику. Денежный вывод соединён с расчётом убытков.
Отдельно проверены основание трудовой роли, связь действия с исполнением, причинность. Специальный режим привлечённого исполнителя неприменим.
Поля фактов · a:статус;b:исполнение;c:причинил
Поля ведомости · who:10 должник 30 исполнитель 0 нет основания 4 пробел фактов 5 пробел закона;company:с должника;worker:с исполнителя
При трёх положительных фактах взыскание 40 только с должника. Отрицательный факт исключает отнесение независимо от пробела по другому признаку.
Все 27 сочетаний. При пробеле нет присуждённой суммы. Внутренний регресс к работнику не исследован. -/
def docketKey : String := "Договор 0, долг 1, нарушение 2 дня 5, кредитор 20, должник 10, непосредственный исполнитель 30. Доказана одна потеря 40. По каждому адресу отдельно запрошено взыскание. Вход 2 означает неполные сведения. · Действие при исполнении работником"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 5 5 0,
   hearing docketKey [1,1,0] 5 5 0,
   hearing docketKey [1,1,2] 5 5 0,
   hearing docketKey [1,0,1] 5 5 0,
   hearing docketKey [1,0,0] 5 5 0,
   hearing docketKey [1,0,2] 5 5 0,
   hearing docketKey [1,2,1] 5 5 0,
   hearing docketKey [1,2,0] 5 5 0,
   hearing docketKey [1,2,2] 5 5 0,
   hearing docketKey [0,1,1] 5 5 0,
   hearing docketKey [0,1,0] 5 5 0,
   hearing docketKey [0,1,2] 5 5 0,
   hearing docketKey [0,0,1] 5 5 0,
   hearing docketKey [0,0,0] 5 5 0,
   hearing docketKey [0,0,2] 5 5 0,
   hearing docketKey [0,2,1] 5 5 0,
   hearing docketKey [0,2,0] 5 5 0,
   hearing docketKey [0,2,2] 5 5 0,
   hearing docketKey [2,1,1] 5 5 0,
   hearing docketKey [2,1,0] 5 5 0,
   hearing docketKey [2,1,2] 5 5 0,
   hearing docketKey [2,0,1] 5 5 0,
   hearing docketKey [2,0,0] 5 5 0,
   hearing docketKey [2,0,2] 5 5 0,
   hearing docketKey [2,2,1] 5 5 0,
   hearing docketKey [2,2,0] 5 5 0,
   hearing docketKey [2,2,2] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let c := ev.history.2.getD 2 0
  effects (act .employee (information a) (information b) (information c) none none)

def separate (ev : Input) : Outcomes :=
  let a := ev.history.2.getD 0 0
  let b := ev.history.2.getD 1 0
  let c := ev.history.2.getD 2 0
  if a*b*c==0 then one [0,0,0] else if a+b+c==3 then one [10,40,0] else one [4,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [who,company,worker] =>
    company+worker≤40 && company==40*bit (who==10) && worker==40*bit (who==30)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[10,40,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[0,0,0]],[[0,0,0]],[[4,0,0]],[[0,0,0]],[[4,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P236

namespace P237
/- 5.12/§ · 292:9 · Obligations.Audit.BookDelegate.routing
Договор 0, долг 1, нарушение 2 дня 5, кредитор 20, должник 10, непосредственный исполнитель 30. Доказана одна потеря 40. По каждому адресу отдельно запрошено взыскание. Вход 2 означает неполные сведения. · На кого направить требование за третье лицо
Сарбаш об исполнителе и прямом основании. Для инициативного исполнения отдельно проверен дефект неденежного предоставления.
Статус, участие в исполнении и причинная связь доказаны. Варианты возложения и его известности относятся к кредитору 20, норма 5 к этому исполнителю.
Поля фактов · how:1 возложено известно 2 скрыто 0 инициативно;lawN:прямое правило;badN:неденежный дефект
Поля ведомости · who:10 должник 30 исполнитель 0 нет основания 4 пробел фактов 5 пробел закона;company:с должника;worker:с исполнителя
При поручении меняет адресата прямое правило, осведомлённость о возложении результата не меняет. При инициативе решает дефект фактического предоставления.
Нет общего вывода о любом третьем лице. Проверены 27 комбинаций одного эпизода, отдельно отмечены пробелы 4 и 5. -/
def docketKey : String := "Договор 0, долг 1, нарушение 2 дня 5, кредитор 20, должник 10, непосредственный исполнитель 30. Доказана одна потеря 40. По каждому адресу отдельно запрошено взыскание. Вход 2 означает неполные сведения. · На кого направить требование за третье лицо"

def inputs : List Input :=
  [hearing docketKey [1,1,1] 5 5 0,
   hearing docketKey [1,1,0] 5 5 0,
   hearing docketKey [1,1,2] 5 5 0,
   hearing docketKey [1,0,1] 5 5 0,
   hearing docketKey [1,0,0] 5 5 0,
   hearing docketKey [1,0,2] 5 5 0,
   hearing docketKey [1,2,1] 5 5 0,
   hearing docketKey [1,2,0] 5 5 0,
   hearing docketKey [1,2,2] 5 5 0,
   hearing docketKey [0,1,1] 5 5 0,
   hearing docketKey [0,1,0] 5 5 0,
   hearing docketKey [0,1,2] 5 5 0,
   hearing docketKey [0,0,1] 5 5 0,
   hearing docketKey [0,0,0] 5 5 0,
   hearing docketKey [0,0,2] 5 5 0,
   hearing docketKey [0,2,1] 5 5 0,
   hearing docketKey [0,2,0] 5 5 0,
   hearing docketKey [0,2,2] 5 5 0,
   hearing docketKey [2,1,1] 5 5 0,
   hearing docketKey [2,1,0] 5 5 0,
   hearing docketKey [2,1,2] 5 5 0,
   hearing docketKey [2,0,1] 5 5 0,
   hearing docketKey [2,0,0] 5 5 0,
   hearing docketKey [2,0,2] 5 5 0,
   hearing docketKey [2,2,1] 5 5 0,
   hearing docketKey [2,2,0] 5 5 0,
   hearing docketKey [2,2,2] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let how := ev.history.2.getD 0 0
  let lawN := ev.history.2.getD 1 0
  let badN := ev.history.2.getD 2 0
  let route : ThirdPartyPayment.Circumstance := if how==0 then .absent else if how==1 then .creditorKnewOrShouldKnow else .existsButNotKnowable
  effects (act (.thirdParty route) (some true) (some true) (some true) (information lawN) (information badN))

def separate (ev : Input) : Outcomes :=
  let how := ev.history.2.getD 0 0
  let lawN := ev.history.2.getD 1 0
  let badN := ev.history.2.getD 2 0
  let d := if how==0 then (if badN==2 then 4 else badN*30) else if lawN==2 then 5 else 10+lawN*20
  one [d,40*bit (d==10),40*bit (d==30)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [who,company,worker] =>
    company+worker≤40 && company==40*bit (who==10) && worker==40*bit (who==30)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[30,0,40]],[[30,0,40]],[[30,0,40]],[[10,40,0]],[[10,40,0]],[[10,40,0]],[[5,0,0]],[[5,0,0]],[[5,0,0]],[[30,0,40]],[[0,0,0]],[[4,0,0]],[[30,0,40]],[[0,0,0]],[[4,0,0]],[[30,0,40]],[[0,0,0]],[[4,0,0]],[[30,0,40]],[[30,0,40]],[[30,0,40]],[[10,40,0]],[[10,40,0]],[[10,40,0]],[[5,0,0]],[[5,0,0]],[[5,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P237

end Obligations.Audit.Trial272.Actors
