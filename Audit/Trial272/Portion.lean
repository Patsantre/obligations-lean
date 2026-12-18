import Audit.Trial272.Kernel
import Audit.BookPersonalMove
import Audit.BookPointClaimsTitle
import Audit.BookPortionRatio
import Audit.BookPortionTests

namespace Obligations.Audit.Trial272.Portion
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer
abbrev DebtFile := ClaimTransfer.File Nat Nat Nat
def debtFile (cash : Bool) (paid : Nat) : DebtFile :=
  let f := BookAssent.deal cash false .book2016
  {f with payments := if paid==0 then [] else [⟨1,41,⟨3,0⟩,.pay ⟨2,3,4,paid,false⟩⟩]}
def titleSheet (f : DebtFile) (day : Nat) :=
  match f.atTime ⟨day,0⟩ with
  | .ok s => [bit s.finding.passes,s.holder,s.holderBalance,s.retained,s.discharged]
  | _ => []

namespace P167
/- 4.2/§ · 215:10 · Obligations.Audit.BookPersonal.classified
Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Личный характер остатка и совпадение переходящего права
Сарбаш. Категории 1 содержание, 2 вред жизни или здоровью, 3 иная неразрывная связь, 0 обычное.
Участники не меняются. Признак личного характера устанавливается для этого права независимо от готовности сторон передать его.
Поля фактов · classN:категория;paid:исполнено;key:относится к долгу
Поля ведомости · reason:1 перешло 2 личное 3 погашено 4 чужой долг;holder:лицо;amount:остаток
Личные права остаются у 3. Если долг уже исполнен, причина отсутствия перехода другая. Чужой идентификатор отбрасывается до квалификации.
Распознавание неразрывной связи по документам не моделируется. Оно открыто за пределами трёх установленных категорий. -/
def docketKey : String := "Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Личный характер остатка и совпадение переходящего права"

def inputs : List Input :=
  [hearing docketKey [1,20,1] 5 5 0,
   hearing docketKey [0,20,1] 5 5 0,
   hearing docketKey [2,20,1] 5 5 0,
   hearing docketKey [3,20,1] 5 5 0,
   hearing docketKey [1,100,1] 5 5 0,
   hearing docketKey [1,20,0] 5 5 0,
   hearing docketKey [0,20,0] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let classN := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let key := ev.history.2.getD 2 0
  let f := debtFile true paid
  let nature : Character := match classN with | 1 => .maintenance | 2 => .lifeOrHealth | 3 => .otherInseparable | _ => .ordinary
  let m := {f.proposal.move with right := if on key then 1 else 8}
  let x := {f with claim := {f.claim with character := nature},proposal := {f.proposal with move := m}}
  match x.atTime ⟨5,0⟩ with
  | .ok s =>
    let r := match s.finding with | .passed => 1 | .personal => 2 | .noExistingBalance => 3 | .wrongRight => 4 | _ => 9
    one [r,s.holder,s.holderBalance]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let classN := ev.history.2.getD 0 0
  let paid := ev.history.2.getD 1 0
  let key := ev.history.2.getD 2 0
  let r := if key==0 then 4 else if paid==100 then 3 else if classN>0 then 2 else 1
  one [r,3+3*bit (r==1),100-paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 1 0
  match sheet with
  | [reason,holder,amount] =>
    holder==3+3*bit (reason==1) && amount+paid==100
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[2,3,80]],[[1,6,80]],[[2,3,80]],[[2,3,80]],[[3,3,0]],[[4,3,80]],[[4,3,80]]] := by
  rw [trial.replay checked]
  rfl
end P167

namespace P168
/- 4.3/1 · 215:43 · Obligations.Audit.BookPointClaims.whole
Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Предмет сделки без особого условия об объёме
Сарбаш, исходно передаётся весь неисполненный остаток. Денежная природа и согласие для полного перехода не изменяют объём.
Частичная передача устанавливается лишь при наличии специального условия о 30 единицах. Неденежное исполнение измеряется в тех же целых единицах.
Поля фактов · money:денежное;consent:согласие;paid:исполнено;clause:особое условие;partialBan:запрещено дробление
Поля ведомости · passed:состоялся переход;holder:держатель;balance:у держателя;old:выделено прежнему;done:исполнено
После исполнения 20 по умолчанию переходит 80. Ограничение в 30 оставляет 50 прежнему кредитору и не создаёт обязательства сверх остатка. Запрет деления не мешает передать остаток целиком, включая случай остатка 20 при лимите 30.
Дополнительные права требуют собственного состава. В этой строке учитывается только передаваемое основное требование. -/
def docketKey : String := "Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Предмет сделки без особого условия об объёме"

def inputs : List Input :=
  [hearing docketKey [1,0,20,0,0] 5 5 0,
   hearing docketKey [1,0,20,1,0] 5 5 0,
   hearing docketKey [0,0,20,0,0] 5 5 0,
   hearing docketKey [0,1,20,0,0] 5 5 0,
   hearing docketKey [1,0,0,0,0] 5 5 0,
   hearing docketKey [1,0,100,0,0] 5 5 0,
   hearing docketKey [1,0,80,1,0] 5 5 0,
   hearing docketKey [1,0,20,0,1] 5 5 0,
   hearing docketKey [1,0,80,1,1] 5 5 0,
   hearing docketKey [0,0,20,0,1] 5 5 0,
   hearing docketKey [1,0,20,1,1] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let money := ev.history.2.getD 0 0
  let consent := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let clause := ev.history.2.getD 3 0
  let partialBan := ev.history.2.getD 4 0
  let base := debtFile (on money) paid
  let x := {base with scope := {principal := if on clause then .amount 30 else .whole, statute := if on partialBan then .prohibits else .ordinary}, proposal := {base.proposal with consent := if on consent then some ⟨5,2,6,⟨4,0⟩⟩ else none}}
  one (titleSheet x 5)

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 2 0
  let clause := ev.history.2.getD 3 0
  let partialBan := ev.history.2.getD 4 0
  let n := 100-paid
  let a := if on clause then min 30 n else n
  if on partialBan && 0<a && a<n then one [0,3,n,0,paid] else one [bit (n>0),if n>0 then 6 else 3,a,n-a,paid]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  let clause := ev.history.2.getD 3 0
  match sheet with
  | [_,_,balance,old,done] =>
    balance+old+done==100 && done==paid && (clause==1 || old==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,6,80,0,20]],[[1,6,30,50,20]],[[1,6,80,0,20]],[[1,6,80,0,20]],[[1,6,100,0,0]],[[0,3,0,0,100]],[[1,6,20,0,80]],[[1,6,80,0,20]],[[1,6,20,0,80]],[[1,6,80,0,20]],[[0,3,80,0,20]]] := by
  rw [trial.replay checked]
  rfl
end P168

namespace P169
/- 4.3/2 · 218:6 · Obligations.Audit.BookPortion.fraction
Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Треть, половина и неделимая счётная единица
Реконструкция доли из условий уступки. Основная норма о возможности частичного перехода денежного требования взята у Сарбаша.
Платёж до уступки уменьшает исходные 100. Числитель и знаменатель взяты из текста. Единица расчёта фиксирована, округление не согласовано.
Поля фактов · paid:уплачено;n:числитель;d:знаменатель
Поля ведомости · status:1 точно 2 дробная единица 3 недопустимо;assigned:перешло;remaining:осталось;size:всего на дату
Треть от 12 равна 4, от 9 равна 3. Для 10 решение в выбранной единице открыто. Нулевой знаменатель и доля свыше единицы некорректны.
Нули при нерешённой точности не задают держателей. Возможное изменение масштаба расчётов отдельно не принято. -/
def docketKey : String := "Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Треть, половина и неделимая счётная единица"

def inputs : List Input :=
  [hearing docketKey [88,1,3] 5 5 0,
   hearing docketKey [90,1,3] 5 5 0,
   hearing docketKey [91,1,3] 5 5 0,
   hearing docketKey [88,2,3] 5 5 0,
   hearing docketKey [88,1,2] 5 5 0,
   hearing docketKey [88,1,0] 5 5 0,
   hearing docketKey [88,4,3] 5 5 0,
   hearing docketKey [88,0,3] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let d := ev.history.2.getD 2 0
  let base := debtFile true paid
  let f := {base with scope := {principal := .fraction n d}}
  match f.atTime ⟨5,0⟩ with
  | .ok s =>
    let x := if s.holder==6 then s.holderBalance else 0
    one [1,x,s.remaining-x,s.remaining]
  | .error .fractionalUnit => one [2,0,0,100-paid]
  | .error .invalidScope => one [3,0,0,100-paid]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paid := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let d := ev.history.2.getD 2 0
  let whole := 100-paid
  if d==0 || n>d then one [3,0,0,whole] else
  match (List.range (whole+1)).find? (fun x => x*d==n*whole) with
  | some k => one [1,k,whole-k,whole]
  | none => one [2,0,0,whole]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 0 0
  let n := ev.history.2.getD 1 0
  let d := ev.history.2.getD 2 0
  match sheet with
  | [status,assigned,remaining,size] =>
    size+paid==100 && (status !=1 || (assigned+remaining==size && assigned*d==n*size))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,4,8,12]],[[2,0,0,10]],[[1,3,6,9]],[[1,8,4,12]],[[1,6,6,12]],[[3,0,0,12]],[[3,0,0,12]],[[1,0,12,12]]] := by
  rw [trial.replay checked]
  rfl
end P169

namespace P170
/- 4.3/3 · 218:37 · Obligations.Audit.BookPortion.boundaries
Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Делимость и затруднение исполнения третьей части
Сарбаш. Для неденежной части учтены делимость и трудности должника. Неопределённость титула при затруднении отражает отдельный пробел модели.
После исполнения 88 остаётся 12. Доля 1/3. Делимость и существенная трудность имеют значения 1 да, 0 нет, 2 неизвестно. Особой нормы и соглашения о раздельности нет.
Поля фактов · cash:денежное;divN:делимо;hard:труднее;assent:согласие
Поля ведомости · status:1 распределено 2 нужна делимость 3 нужны сведения о бремени 4 правовой вопрос;new:к 6;old:к 3
Делимая часть 4 передаётся при отсутствии бремени. Согласие снимает проверку трудности, но не делает неделимое делимым. Неизвестность отмечена по своему основанию.
Бремя и титул при значительном затруднении разведены. Нули при статусах 2–4 не являются решением об отказе. -/
def docketKey : String := "Долг 1 лица 2 перед 3, предмет 4, исходный объём 100, исполнение в день 3, сделка 5 в день 5 приобретателю 6. Сумма на момент перехода всякий раз читается из журнала · Делимость и затруднение исполнения третьей части"

def inputs : List Input :=
  [hearing docketKey [0,1,0,0] 5 5 0,
   hearing docketKey [0,0,0,0] 5 5 0,
   hearing docketKey [0,2,0,0] 5 5 0,
   hearing docketKey [0,1,2,0] 5 5 0,
   hearing docketKey [0,1,1,0] 5 5 0,
   hearing docketKey [0,1,1,1] 5 5 0,
   hearing docketKey [0,0,0,1] 5 5 0,
   hearing docketKey [1,2,0,0] 5 5 0]

def actual (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let divN := ev.history.2.getD 1 0
  let hard := ev.history.2.getD 2 0
  let assent := ev.history.2.getD 3 0
  let base := debtFile (on cash) 88
  let k := fun (x : Nat) => if x==2 then none else some (on x)
  let scope := {BookPortion.part with divisible := k divN,significantlyHarder := k hard}
  let f := {base with scope := scope,proposal := {base.proposal with consent := if on assent then some ⟨5,2,6,⟨4,0⟩⟩ else none}}
  match f.atTime ⟨5,0⟩ with
  | .ok s =>
    let x := if s.holder==6 then s.holderBalance else 0
    one [1,x,s.remaining-x]
  | .error .divisibilityEvidence => one [2,0,0]
  | .error .burdenEvidence => one [3,0,0]
  | .error .burdensomeTitle => one [4,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let cash := ev.history.2.getD 0 0
  let divN := ev.history.2.getD 1 0
  let hard := ev.history.2.getD 2 0
  let assent := ev.history.2.getD 3 0
  if on cash then one [1,4,8] else if divN==2 then one [2,0,0] else if divN==0 then one [1,0,12]
  else if assent==1 || hard==0 then one [1,4,8] else one [5-hard,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,new,old] =>
    new+old==12*bit (status==1) && new≤4
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,4,8]],[[1,0,12]],[[2,0,0]],[[3,0,0]],[[4,0,0]],[[1,4,8]],[[1,0,12]],[[1,4,8]]] := by
  rw [trial.replay checked]
  rfl
end P170

end Obligations.Audit.Trial272.Portion
