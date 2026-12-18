import Audit.Trial272.Kernel
import Audit.BookAssentTests
import Audit.BookTriggerDateTests
import Obligations.FutureClaim

namespace Obligations.Audit.Trial272.Future
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer
def exercise : ExerciseTerms := {maturity := .fixed ⟨12,12,by decide⟩}

namespace P182
/- 4.8/1 · 228:28 · Obligations.Audit.BookTriggerDate.delayedEvidence
Установлено соглашение о будущем праве, дополнительно проверяются его источник, реестр и прежнее звено. Срок исполнения 12 сам по себе не переносит переход · Отметка в реестре будущих требований
Сарбаш об индивидуализации. В программе отделён момент выбора позиции от доступности подтверждающей выписки.
Сделка 1 согласована 4, ячейка 2. Денежное требование 3 по договору 7 к должнику 2 на 100 возникает в день 7, прежний кредитор 4, приобретатель 6. Запись подтверждена в указанную дату.
Поля фактов · fixedDay:обозначено;knownDay:выписка;refN:право в ячейке;cut:оценка;seen:известно по
Поля ведомости · status:1 перешло 2 нет доказательства 3 другое требование 4 не возникло;holder:носитель;amount:у 6;whenN:дата перехода
Позднее подтверждение позволяет отнести переход к дню 7. Описание после дня 7 или отсутствие подтверждения на срезе знания не даёт титула. Чужая запись оставляет 4.
Выбор в реестре после нужного момента здесь не восполняет описание. Нулевой держатель при неизвестности не означает прекращения. -/
def docketKey : String := "Установлено соглашение о будущем праве, дополнительно проверяются его источник, реестр и прежнее звено. Срок исполнения 12 сам по себе не переносит переход · Отметка в реестре будущих требований"

def inputs : List Input :=
  [hearing docketKey [6,10,3] 7 11 0,
   hearing docketKey [6,10,3] 7 8 0,
   hearing docketKey [6,10,3] 7 10 0,
   hearing docketKey [8,10,3] 7 11 0,
   hearing docketKey [7,10,3] 7 11 0,
   hearing docketKey [6,10,8] 7 11 0,
   hearing docketKey [6,10,3] 6 11 0,
   hearing docketKey [6,7,3] 7 8 0]

def actual (ev : Input) : Outcomes :=
  let fixedDay := ev.history.2.getD 0 0
  let knownDay := ev.history.2.getD 1 0
  let refN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let r : Future.Right Nat Nat Nat := {claim := ⟨3,2,4,9,100,true,.ordinary⟩,contract := 7,category := 71,arose := ⟨7,0⟩,available := ⟨7,0⟩,exercise := exercise}
  let d : Future.Deal Nat Nat Nat := {id := 1,assignor := 4,assignee := 6,agreed := ⟨4,0⟩,description := {selection := .register 2,contract := some 7}}
  let reg : Future.Register Nat := {completeThrough := ⟨12,0⟩,designations := [⟨1,2,refN,⟨fixedDay,0⟩,⟨knownDay,0⟩⟩]}
  match d.atTime r {register := reg} ⟨cut,0⟩ ⟨seen,0⟩ with
  | .error .identityEvidence => one [2,0,0,0]
  | .ok ⟨.notArisen,none⟩ => one [4,0,0,0]
  | .ok ⟨stage,some f⟩ =>
    match f.atTime ⟨cut,0⟩ with
    | .ok a =>
      let t := match stage with | .identified _ u => u.day | _ => 0
      one [if a.finding.passes then 1 else 3,a.holder,if a.holder==6 then a.holderBalance else 0,t]
    | _ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let fixedDay := ev.history.2.getD 0 0
  let knownDay := ev.history.2.getD 1 0
  let refN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  if cut<7 then one [4,0,0,0] else if knownDay>seen || fixedDay>7 then one [2,0,0,0]
  else if refN==3 then one [1,6,100,7] else one [3,4,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,holder,amount,whenN] =>
    amount==100*bit (holder==6) && whenN==7*bit (status==1)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,6,100,7]],[[2,0,0,0]],[[1,6,100,7]],[[2,0,0,0]],[[1,6,100,7]],[[3,4,0,0]],[[4,0,0,0]],[[1,6,100,7]]] := by
  rw [trial.replay checked]
  rfl
end P182

namespace P183
/- 4.8/2 · 229:28 · Obligations.ClaimTransfer.Future.scheduledAfterAcquisition
Установлено соглашение о будущем праве, дополнительно проверяются его источник, реестр и прежнее звено. Срок исполнения 12 сам по себе не переносит переход · Передача остатка будущим приобретателем 6 далее лицу 9
Сарбаш, нельзя передать право прежде его приобретения. Порядок совпадающих переходов установлен для двух договоров.
Лицо 3 держит денежный долг 1 на 100 с начала. В день 3 должник платит 3. Лицо 6 в день 2 заключает сделку 8 с 9, а в день 5 само приобретает остаток по сделке 5. Указан самый ранний договорный день дальнейшего перехода.
Поля фактов · start:не ранее;paid:уплачено;cut:день
Поля ведомости · holder:кредитор;assignedDay:второй переход;left:остаток;stages:число переходов
По условию с дня 4 право у 9 не раньше дня 5. В день 5 обе передачи могут состояться подряд. При условии с 7 промежуточным кредитором остаётся 6.
До первого перехода нет права распоряжения этим остатком у 6. Предшествующее исполнение 100 исключает оба перехода. -/
def docketKey : String := "Установлено соглашение о будущем праве, дополнительно проверяются его источник, реестр и прежнее звено. Срок исполнения 12 сам по себе не переносит переход · Передача остатка будущим приобретателем 6 далее лицу 9"

def inputs : List Input :=
  [hearing docketKey [4,20] 5 10 0,
   hearing docketKey [4,20] 4 10 0,
   hearing docketKey [5,20] 5 10 0,
   hearing docketKey [7,20] 5 10 0,
   hearing docketKey [7,20] 7 10 0,
   hearing docketKey [4,60] 5 10 0,
   hearing docketKey [4,100] 5 10 0]

def actual (ev : Input) : Outcomes :=
  let start := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let base := BookAssent.deal true false .book2016
  let f := {base with payments := [⟨1,41,⟨3,0⟩,.pay ⟨2,3,4,paid,false⟩⟩]}
  let r : Future.Right Nat Nat Nat := {claim := f.claim,contract := 7,category := 71,arose := ⟨0,0⟩,available := ⟨0,0⟩,exercise := exercise}
  let c : Future.Deal Nat Nat Nat := {id := 8,assignor := 6,assignee := 9,agreed := ⟨2,0⟩,description := {selection := .named 1},clock := .notBefore ⟨start,0⟩}
  let t : Surety.Moment := ⟨cut,0⟩
  match c.afterPurchase r f {completeThrough := ⟨10,0⟩} t ⟨10,0⟩ with
  | .ok (stage,chain) =>
    match chain.atTime t,chain.transfersAt t with
    | .ok s,.ok steps =>
      let u := match stage with | .identified _ atTime => atTime.day | _ => 0
      one [s.account.holder,u,s.account.remaining,steps.length]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let start := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let n := 100-paid
  if n==0 || cut<5 then one [3,0,n,0] else if cut<start then one [6,0,n,1] else one [9,max start 5,n,2]

def balance (ev : Input) (sheet : Record) : Bool :=
  let start := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [holder,assignedDay,left,stages] =>
    left+paid==100 && (holder !=9 || (assignedDay≥5 && assignedDay≥start && stages==2))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[9,5,80,2]],[[3,0,80,0]],[[9,5,80,2]],[[6,0,80,1]],[[9,7,80,2]],[[9,5,40,2]],[[3,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P183

end Obligations.Audit.Trial272.Future
