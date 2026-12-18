import Audit.Trial272.Kernel
import Audit.BookImpossibleTests
import Audit.BookPointLossEnd
import Obligations.ImpossibilityExamples

namespace Obligations.Audit.Trial272.CanvasLoss
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Discharge Impossibility
open ClaimTransfer.Statutory (Evidence)
def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
def delivery : Key String := ⟨"продажа","картина","продавец","покупатель"⟩
def price : Key String := ⟨delivery.contract,"цена",delivery.creditor,delivery.debtor⟩
def refund : Key String := {delivery with duty := "вернуть аванс"}
def duty (k : Key String) (n : Nat) (divisible : Bool) (late := 21)
    (paid : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t late)
  ⟨{schedule := ⟨ref,t 1,n,[⟨t late,n⟩],paid,t 40⟩},divisible⟩
def entry (k : Key String) (id : String) (day : Nat) (p := Extent.whole) : Discharge.Record String String :=
  ⟨k,id,t day,p,yes,.performance yes yes⟩
def painting := duty delivery 1 false
def exchange : ReciprocalPerformance.Exchange String Nat :=
  ⟨delivery.debtor,delivery.creditor,1,120000,by decide,by decide,id,id⟩
def risk : PriceTerms String := ⟨price,no,no,yes⟩
def destroyed : Loss String := {
  id := "гибель картины",target := delivery,when := t 15,occurred := yes,
  means := ⟨no,no,yes⟩,debtorRisk := .assessed no,otherCreditorRisk := no,creditorCausedByFault := no}
def damageFile (againstSeller : Bool) : Damages.File String String :=
  let (debtor,creditor) := if againstSeller then (delivery.debtor,delivery.creditor) else (delivery.creditor,delivery.debtor)
  let ref := Damages.Ref.mk delivery.contract delivery.duty destroyed.id debtor creditor destroyed.when
  {ref,market := ⟨"Москва","рубль",none,none,none,none,[]⟩,completeThrough := t 40,
   heads := [⟨"доказанные расходы",t 16,yes,.actual (.established 18000 (t 16))⟩],
   receipts := [⟨ref,"выплаченная часть","рубль",t 18,t 18,.paidDamages,5000⟩]}

namespace P265
/- 6.10/1 · 327:37 · Obligations.Audit.BookImpossible.alternatives
Возможно ли включение обязательства передать одну картину в книгу
Сарбаш об изначально невозможном предмете. Неопределённость названа отдельно.
При заключении договора проверяем личную передачу, доступность законного перевозчика и постоянный характер препятствия. Каждое значение 2 означает пробел в сведениях.
Поля фактов · selfN:лично;ship:через перевозчика;foreverN:навсегда
Поля ведомости · openN:пробел;bound:долг возник;qty:остаток к передаче
Законный путь сохраняет долг, даже если альтернативы неизвестны. Подтверждённая временность также исключает первоначальную окончательную невозможность.
По неизвестным фактам предъявлены оба достижимых остатка. Не рассматриваем оценку расходов на перевозчика. -/
def docketKey : String := "Возможно ли включение обязательства передать одну картину в книгу"

def inputs : List Input :=
  [hearing docketKey [0,1,1] 1 1 0,
   hearing docketKey [0,1,0] 1 1 0,
   hearing docketKey [0,1,2] 1 1 0,
   hearing docketKey [0,0,1] 1 1 0,
   hearing docketKey [0,0,0] 1 1 0,
   hearing docketKey [0,0,2] 1 1 0,
   hearing docketKey [0,2,1] 1 1 0,
   hearing docketKey [0,2,0] 1 1 0,
   hearing docketKey [0,2,2] 1 1 0,
   hearing docketKey [1,1,1] 1 1 0,
   hearing docketKey [1,1,0] 1 1 0,
   hearing docketKey [1,1,2] 1 1 0,
   hearing docketKey [1,0,1] 1 1 0,
   hearing docketKey [1,0,0] 1 1 0,
   hearing docketKey [1,0,2] 1 1 0,
   hearing docketKey [1,2,1] 1 1 0,
   hearing docketKey [1,2,0] 1 1 0,
   hearing docketKey [1,2,2] 1 1 0,
   hearing docketKey [2,1,1] 1 1 0,
   hearing docketKey [2,1,0] 1 1 0,
   hearing docketKey [2,1,2] 1 1 0,
   hearing docketKey [2,0,1] 1 1 0,
   hearing docketKey [2,0,0] 1 1 0,
   hearing docketKey [2,0,2] 1 1 0,
   hearing docketKey [2,2,1] 1 1 0,
   hearing docketKey [2,2,0] 1 1 0,
   hearing docketKey [2,2,2] 1 1 0]

def actual (ev : Input) : Outcomes :=
  let selfN := ev.history.2.getD 0 0
  let ship := ev.history.2.getD 1 0
  let foreverN := ev.history.2.getD 2 0
  let runOne := fun (v : Bool) =>
    let fill := fun (n : Nat) => if n==2 then v else on n
    let evN := fun (n : Nat) => if n==2 then Evidence.pending else .decided (fill n) (t 1)
    let via := ship
    let means := Impossibility.Means.mk (evN selfN) (evN via) (evN foreverN)
    let complete := fun n => Evidence.decided (fill n) (t 1)
    (means,Impossibility.Means.mk (complete selfN) (complete via) (complete foreverN))
  let oneResult := fun m => do
    let d ← atFormation m painting (t 1)
    match d with
    | none => pure [0,0]
    | some loan =>
      let book : Book String String := {duties := [loan]}
      return [1,← book.remaining delivery (t 1) (t 1)]
  match oneResult (runOne false).1 with
  | .ok a => one (0::a)
  | .error (.factNeeded _) =>
    let probe := fun (ok : Bool) =>
      let (x,y) := runOne ok
      oneResult {y with permanent := if foreverN==2 then .decided (!ok) (t 1) else x.permanent}
    match probe false,probe true with
    | .ok a,.ok b => [1::a,1::b]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let selfN := ev.history.2.getD 0 0
  let ship := ev.history.2.getD 1 0
  let foreverN := ev.history.2.getD 2 0
  if selfN==1 || ship==1 || foreverN==0 then one [0,1,1] else
  if selfN+ship+foreverN==1 then one [0,0,0] else [[1,0,0],[1,1,1]]

def balance (ev : Input) (sheet : Record) : Bool :=
  let selfN := ev.history.2.getD 0 0
  let ship := ev.history.2.getD 1 0
  let foreverN := ev.history.2.getD 2 0
  match sheet with
  | [openN,bound,qty] =>
    qty==bound && qty<=1 && (openN==0 || selfN==2 || ship==2 || foreverN==2)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,0,0]],[[0,1,1]],[[1,0,0],[1,1,1]],[[1,0,0],[1,1,1]],[[0,1,1]],[[1,0,0],[1,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[0,1,1]],[[1,0,0],[1,1,1]],[[0,1,1]],[[1,0,0],[1,1,1]],[[1,0,0],[1,1,1]],[[0,1,1]],[[1,0,0],[1,1,1]]] := by
  rw [trial.replay checked]
  rfl

theorem otherRoute (u v : Option Bool) : BookImpossible.admit u (some true) v = some true := by
  rw [BookImpossible.alternatives]
  simp
end P265

namespace P266
/- 6.10/2 · 329:8 · Obligations.Audit.BookPointLoss.risk
Гибель картины после полной предоплаты и требование убытков
Сарбаш о вине кредитора. Параметры цены, размера расходов и денежного возмещения и отдельное возложение риска помимо вины добавлены как условия расчёта.
Уплачено 120000 в день 8, гибель в день 15. По иным условиям при гибели прекращается цена, если риск не на покупателе. Доказанные расходы продавца 18000, получено 5000 по этой статье.
Поля фактов · buyer:виноват покупатель;retains:риск цены у покупателя;lost:гибель подтверждена;otherN:отдельное основание ответственности покупателя
Поля ведомости · cred:ответственность покупателя;deb:ответственность продавца;kindN:натура;barred:нет возврата по вине;money:возврат аванса;award:остаток убытков продавца
Вина покупателя исключает возврат и оставляет к взысканию с него 13000. При случайной гибели возврат зависит от риска цены. При установленной вине смена этого риска сумму не меняет. Иное основание ответственности может дать продавцу 13000 и не исключить сам возврат аванса.
Обратное взыскание ранее уплаченных 5000 при отсутствии ответственности требует отдельного основания. Проверяется только требование продавца. -/
def docketKey : String := "Гибель картины после полной предоплаты и требование убытков"

def inputs : List Input :=
  [hearing docketKey [1,0,1,0] 20 30 0,
   hearing docketKey [0,0,1,0] 20 30 0,
   hearing docketKey [0,1,1,0] 20 30 0,
   hearing docketKey [1,1,1,0] 20 30 0,
   hearing docketKey [0,0,0,0] 20 30 0,
   hearing docketKey [0,0,1,1] 20 30 0,
   hearing docketKey [0,1,1,1] 20 30 0,
   hearing docketKey [1,0,1,1] 20 30 0,
   hearing docketKey [0,0,0,1] 20 30 0]

def actual (ev : Input) : Outcomes :=
  let buyer := ev.history.2.getD 0 0
  let retains := ev.history.2.getD 1 0
  let lost := ev.history.2.getD 2 0
  let otherN := ev.history.2.getD 3 0
  let b : Book String String := {duties := [painting,duty price 120000 true 10 [⟨t 8,120000⟩]]}
  let e := {destroyed with occurred := if on lost then yes else no,creditorCausedByFault := if on buyer then yes else no,otherCreditorRisk := if on otherN then yes else no}
  let terms := {risk with buyerBearsPriceRisk := if on retains then yes else no,otherGroundEndsPriceAtLoss := yes}
  match e.apply b (t 20) (t 30) with
  | .error _ => []
  | .ok res =>
    match res.price exchange terms,res.inKind,res.lossAward false (damageFile false) (fun _ n => n) with
    | .ok p,.ok available,.ok award =>
      let claim := match award.damagesDuty with
        | some ⟨x,y,.perform n⟩ => if x==delivery.creditor && y==delivery.debtor then n else 0
        | _ => 0
      one [bit res.creditorAnswers,bit res.debtorAnswers,available,p.barredByCreditorFault,p.returnPrincipal,claim]
    | _,_,_ => []

def separate (ev : Input) : Outcomes :=
  let buyer := ev.history.2.getD 0 0
  let retains := ev.history.2.getD 1 0
  let lost := ev.history.2.getD 2 0
  let otherN := ev.history.2.getD 3 0
  let charged := buyer * lost
  let liable := max charged (otherN*lost)
  one [liable,0,1-lost,120000*charged,120000*(lost-charged)*(1-retains),(18000-5000)*liable]

def balance (ev : Input) (sheet : Record) : Bool :=
  let lost := ev.history.2.getD 2 0
  match sheet with
  | [cred,deb,kindN,barred,money,award] =>
    cred+deb<=1 && barred+money<=120000 && award+5000*cred==18000*cred && kindN+lost==1
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,0,120000,0,13000]],[[0,0,0,0,120000,0]],[[0,0,0,0,0,0]],[[1,0,0,120000,0,13000]],[[0,0,1,0,0,0]],[[1,0,0,0,120000,13000]],[[1,0,0,0,0,13000]],[[1,0,0,120000,0,13000]],[[0,0,1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P266

end Obligations.Audit.Trial272.CanvasLoss
