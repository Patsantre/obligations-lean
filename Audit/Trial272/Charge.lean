import Audit.Trial272.Kernel
import Audit.BookPointLossPrice
import Audit.BookTripleOrder
import Audit.Trial272.Interest
import Audit.Trial272.Recover
import Obligations.InterestTerms

namespace Obligations.Audit.Trial272.Charge
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Damages Damages.DefaultInterest Interest

namespace P218
/- 5.4/4 · 270:15 · Obligations.Audit.BookTriple.penalty
Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Переплата по процентам при трёх остатках
Реконструкция очередности из расчёта проекта при правомерном сочетании требований. Разрешение сочетания принято в пределах дела.
Оплата цены 5000 в день 3. Ущерб 250, зачётный штраф 40. Раздельные платежи по процентам, штрафу и убыткам. Избыток оплаты процентов покрывает сначала убытки.
Поля фактов · i:проценты;p:штраф;y:убытки
Поля ведомости · charge:остаток процентов;pen:остаток штрафа;loss:остаток убытков;due:всего
Платёж 210 по процентам исчерпывает проценты и убытки, 211 впервые уменьшает штраф. Остатки сверены с общим пределом.
Очередность в расчёте не приписывается Сарбашу как разрешение всех сочетаний санкций. -/
def docketKey : String := "Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Переплата по процентам при трёх остатках"

def inputs : List Input :=
  [hearing docketKey [210,0,0] 4 4 0,
   hearing docketKey [211,0,0] 4 4 0,
   hearing docketKey [200,0,0] 4 4 0,
   hearing docketKey [150,0,0] 4 4 0,
   hearing docketKey [210,30,0] 4 4 0,
   hearing docketKey [210,0,10] 4 4 0,
   hearing docketKey [0,0,0] 4 4 0,
   hearing docketKey [0,0,120] 4 4 0,
   hearing docketKey [210,50,0] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let i := ev.history.2.getD 0 0
  let p := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  let f := report 250 i y
  let doc := {f with receipts := ⟨f.ref,12,9,atDay 4,atDay 4,.paidPenalty,p⟩ :: f.receipts}
  match (ledger (debt 5000) 3).accrued ev.cut ev.knownThrough,Recover.fine 40 with
  | .ok u,.ok n =>
    let q := PenaltyRecovery.settleAmounts doc (.ok true) .offset (.ok n) (.ok u.amount) ev.cut ev.knownThrough true
    let due : CourtInterestSettlement.AmountsDue := ⟨u.amount,n,250-u.amount-n⟩
    let leftN := CourtInterestSettlement.allocate due ⟨i,p,y⟩
    match q.interest,q.penalty,q.damages with
    | .ok a,.ok b,.ok c => one [a,b,c,leftN.total]
    | _,_,_ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let i := ev.history.2.getD 0 0
  let p := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  let net := 250-(i+p+y)
  let a := min net (150-i)
  let b := min (40-p) (net-a)
  one [a,b,net-a-b,net]

def balance (ev : Input) (sheet : Record) : Bool :=
  let i := ev.history.2.getD 0 0
  let p := ev.history.2.getD 1 0
  let y := ev.history.2.getD 2 0
  match sheet with
  | [charge,pen,loss,due] =>
    charge+pen+loss==due && due==250-(i+p+y) && pen≤40 && charge≤150 && loss≤60
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,40,0,40]],[[0,39,0,39]],[[0,40,10,50]],[[0,40,60,100]],[[0,10,0,10]],[[0,30,0,30]],[[150,40,60,250]],[[130,0,0,130]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

open CourtInterestSettlement in
theorem fineBound (d p : AmountsDue) : (allocate d p).penalty =
    min (d.penalty-p.penalty) (d.total-p.total-(allocate d p).interest) := BookTriple.penalty d p
end P218

namespace P219
/- 5.4/5 · 271:25 · Obligations.Audit.BookPointLoss.compound
Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Договор о процентах на просроченные проценты
Сарбаш о сложных процентах. Варианты при нехватке доказательств являются реконструкцией.
Цена не оплачена, проценты за 3 созревают к концу этого дня при раннем условии. Раздельно подтверждается применимость условия и предпринимательский характер у обеих сторон. 2 означает неизвестность.
Поля фактов · applies:оговорка применима;biz:обе стороны;dueDay:день созревания;paidN:платёж процентов в день 3
Поля ведомости · permit:1 разрешено 0 нет 2 открыто;gross:начислено;net:не уплачено
Разница 1 требует непогашенных созревших процентов. При неизвестном статусе и неоплате возможны 200 и 201, при платеже 100 обе ветви дают 100 остатка.
Значение 2 в разрешении не является положительным ответом. Если обе проекции совпадают, денежного пробела нет. -/
def docketKey : String := "Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Договор о процентах на просроченные проценты"

def inputs : List Input :=
  [hearing docketKey [1,1,3,0] 4 4 0,
   hearing docketKey [1,0,3,0] 4 4 0,
   hearing docketKey [0,1,3,0] 4 4 0,
   hearing docketKey [1,2,3,0] 4 4 0,
   hearing docketKey [1,2,4,0] 4 4 0,
   hearing docketKey [1,1,4,0] 4 4 0,
   hearing docketKey [1,1,3,100] 4 4 0,
   hearing docketKey [1,2,3,100] 4 4 0,
   hearing docketKey [0,2,3,0] 4 4 0]

def actual (ev : Input) : Outcomes :=
  let applies := ev.history.2.getD 0 0
  let biz := ev.history.2.getD 1 0
  let dueDay := ev.history.2.getD 2 0
  let paidN := ev.history.2.getD 3 0
  let a := ledger (debt 0) 3
  let f := report 0 0 0
  let doc := {f with receipts := [⟨f.ref,10,9,atDay 3,atDay 3,.paidInterest395,paidN⟩]}
  let evidence := fun n : Nat => if n==2 then ClaimTransfer.Statutory.Evidence.pending else .decided (on n) (atDay 3)
  let terms : CompoundTerms Nat Nat := ⟨a.ref,.agreement 12 (evidence biz),evidence applies,fun day => day==dueDay,fun _ => .liable⟩
  let flag := match terms.allowed a.ref ev.knownThrough with | .ok b => bit b | _ => 2
  let run := fun (t : CompoundTerms Nat Nat) => a.price doc {compound := some t} ev.cut ev.knownThrough
  match run terms with
  | .ok v => one [flag,v.awarded,v.awarded-paidN]
  | .error .compoundEvidence =>
    match a.price doc {} ev.cut ev.knownThrough,run {terms with basis := .agreement 12 (evidence 1),applicable := evidence 1} with
    | .ok l,.ok h => [[flag,l.awarded,l.awarded-paidN],[flag,h.awarded,h.awarded-paidN]]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let applies := ev.history.2.getD 0 0
  let biz := ev.history.2.getD 1 0
  let dueDay := ev.history.2.getD 2 0
  let paidN := ev.history.2.getD 3 0
  let k := if applies==0 || biz==0 then 0 else max applies biz
  let startN := [k,200,200-paidN]
  if dueDay==4 || paidN≥100 || k==0 then one startN else if k==1 then one [1,201,201] else [startN,[2,201,201]]

def balance (ev : Input) (sheet : Record) : Bool :=
  let dueDay := ev.history.2.getD 2 0
  let paidN := ev.history.2.getD 3 0
  match sheet with
  | [permit,gross,net] =>
    net+paidN==gross && gross≥200 && gross≤201 && (gross==200 || (permit>0 && paidN==0 && dueDay==3))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,201,201]],[[0,200,200]],[[0,200,200]],[[2,200,200],[2,201,201]],[[2,200,200]],[[1,200,200]],[[1,200,100]],[[2,200,100]],[[0,200,200]]] := by
  rw [trial.replay checked]
  rfl
end P219

namespace P220
/- 5.4/6 · 272:32 · Obligations.Damages.DefaultInterest.acceptedAwardMeetsFloor
Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Контроль нижней границы уменьшения процентов
Сарбаш о минимуме. Программа разделяет вывод о допустимости снижения и проверку величины.
На основной долг начисляется по договору 2% в сутки. Заявление и явная несоразмерность подтверждены отдельно. Решение за два дня известно 5. Итоговое уменьшение на входе не предполагается.
Поля фактов · proposal:сумма в представленном акте;motion:заявление;x:платёж цены 3;seen:известно по
Поля ведомости · floorN:минимум;gross:без уменьшения;status:1 принят расчёт 2 ниже 3 нет оснований;award:к учёту
Предложенные 199 ниже порога 200 при полном долге, но выше порога 150 при частичной оплате. Без заявления неизменный расчёт допустим.
Проверяется допустимость представленного акта в предпосылках дела, судейская оценка несоразмерности не выводится из ставки. -/
def docketKey : String := "Продолжение расчёта по цене 10000 из группы Interest. Тот же график, эпизод 3, стороны 4 и 5. Проценты на начало дня, при ставке 1% в сутки. Дата оценки 4, день 5 для оценки судебного решения. · Контроль нижней границы уменьшения процентов"

def inputs : List Input :=
  [hearing docketKey [200,1,0] 4 5 0,
   hearing docketKey [199,1,0] 4 5 0,
   hearing docketKey [201,1,0] 4 5 0,
   hearing docketKey [200,0,0] 4 5 0,
   hearing docketKey [200,1,0] 4 4 0,
   hearing docketKey [199,1,5000] 4 5 0,
   hearing docketKey [400,0,0] 4 5 0]

def actual (ev : Input) : Outcomes :=
  let proposal := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let x := ev.history.2.getD 2 0
  let a := {ledger (debt x) 3 with special := some (.agreement 7,fun _ => some 73000)}
  let j : InterestReview Nat Nat := ⟨a.ref,9,ev.cut,atDay 5,on motion,true,proposal,none,none⟩
  match a.accrued ev.cut ev.knownThrough true,a.accrued ev.cut ev.knownThrough with
  | .ok l,.ok h =>
    match a.price (report 0 0 0) {review := some j} ev.cut ev.knownThrough with
    | .ok z => one [l.amount,h.amount,1,z.awarded]
    | .error (.belowFloor n) => if n==l.amount then one [n,h.amount,2,0] else []
    | .error .invalidReduction => one [l.amount,h.amount,3,0]
    | _ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let proposal := ev.history.2.getD 0 0
  let motion := ev.history.2.getD 1 0
  let x := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  let u := 200-x/100
  if seen<5 || proposal==2*u then one [u,2*u,1,2*u]
  else if motion==0 || proposal>2*u then one [u,2*u,3,0]
  else if proposal<u then one [u,2*u,2,0] else one [u,2*u,1,proposal]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [floorN,gross,status,award] =>
    gross==2*floorN && (if status==1 then floorN≤award && award≤gross else award==0)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[200,400,1,200]],[[200,400,2,0]],[[200,400,1,201]],[[200,400,3,0]],[[200,400,1,400]],[[150,300,1,199]],[[200,400,1,400]]] := by
  rw [trial.replay checked]
  rfl

theorem threshold (l p n : Nat) (ok : checkFloor (Key := Nat) l p = .ok n) : l≤n := acceptedAwardMeetsFloor ok
end P220

end Obligations.Audit.Trial272.Charge
