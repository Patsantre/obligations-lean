import Audit.Trial272.Kernel
import Audit.AssignmentRiskConsistency
import Audit.BookCessionRiskTests
import Audit.BookPointClaimsTerms
import Obligations.AssignmentWarrantyRemedies

namespace Obligations.Audit.Trial272.Seller
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open ClaimTransfer ClaimTransfer.Warranty BookCessionRisk

namespace P189
/- 4.11/1 · 234:14 · Obligations.Audit.BookCessionRisk.separate
Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Что предъявить продавцу права
Сарбаш о действительности и особом обеспечении. Условия расчёта срока и лимита из модели поручительства.
Платёж должника в день 19, срок 20. У продавца отдельное письменное поручительство только при ненулевом лимите. Недействительность подтверждена к 8.
Поля фактов · paidN:оплачено;defect:доказан порок;capN:лимит;cut:срез
Поля ведомости · breaches:нарушений;back:возврат;loss:убытки;gapN:нужна оценка обеспечения;sure:по поручительству
При неплатеже и отсутствии поручительства возврат цены не возникает. Порок открывает возврат, а судьба обеспечения требует отдельной оценки.
Ноль при флаге нехватки доказательств не является отказом по существу. -/
def docketKey : String := "Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Что предъявить продавцу права"

def inputs : List Input :=
  [hearing docketKey [1000,0,4500] 21 25 0,
   hearing docketKey [1000,0,0] 21 25 0,
   hearing docketKey [1000,1,4500] 21 25 0,
   hearing docketKey [1000,1,0] 21 25 0,
   hearing docketKey [1000,0,11000] 21 25 0,
   hearing docketKey [1000,0,4500] 20 25 0,
   hearing docketKey [10000,0,4500] 21 25 0,
   hearing docketKey [8000,0,4500] 21 25 0]

def actual (ev : Input) : Outcomes :=
  let paidN := ev.history.2.getD 0 0
  let defect := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  match BookCessionRisk.result paidN cut (on defect) (if capN==0 then none else some capN) with
  | .ok xs => one xs
  | _ => []

def separate (ev : Input) : Outcomes :=
  let paidN := ev.history.2.getD 0 0
  let defect := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  let cut := ev.cut.day
  if defect==1 then one [1,7000,0,bit (capN>0),0]
  else one [0,0,0,0,if cut>20 then min (10000-paidN) capN else 0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paidN := ev.history.2.getD 0 0
  let defect := ev.history.2.getD 1 0
  let capN := ev.history.2.getD 2 0
  match sheet with
  | [breaches,back,loss,gapN,sure] =>
    sure≤capN && sure+paidN≤10000 && back==7000*breaches && (back==0 || sure==0) && loss==0 && gapN≤defect
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,0,0,0,4500]],[[0,0,0,0,0]],[[1,7000,0,1,0]],[[1,7000,0,0,0]],[[0,0,0,0,9000]],[[0,0,0,0,0]],[[0,0,0,0,0]],[[0,0,0,0,2000]]] := by
  rw [trial.replay checked]
  rfl
end P189

namespace P190
/- 4.11/2 · 235:16 · Obligations.Audit.BookPointClaims.insufficient
Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Недостаточность или отсутствие предмета уступки
Сарбаш о наличии права. Сопоставление обещанного минимума с остатком на момент перехода.
По исходной выписке 1000 погашены 6, следующий платёж уже в момент перехода 7. Договор называет конкретное право. Проверен также полный инвентарь без него.
Поля фактов · presentN:есть право;volume:обещано;cut:срез
Поля ведомости · reviewed:наступила проверка;absentN:нет права;shortN:меньше обещанного;missing:недостаёт
На границе 9000 нарушения нет. При 9001 недостаёт одной единицы. Отсутствие права образует другое основание.
Недостающие единицы не тождественны сумме присуждаемых убытков. -/
def docketKey : String := "Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Недостаточность или отсутствие предмета уступки"

def inputs : List Input :=
  [hearing docketKey [1,10000] 20 25 0,
   hearing docketKey [1,9000] 20 25 0,
   hearing docketKey [1,9001] 20 25 0,
   hearing docketKey [1,10000] 7 25 0,
   hearing docketKey [1,10000] 6 25 0,
   hearing docketKey [0,10000] 20 25 0,
   hearing docketKey [0,10000] 6 25 0]

def actual (ev : Input) : Outcomes :=
  let presentN := ev.history.2.getD 0 0
  let volume := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let capN := match b.rightAt right.claim.id ⟨7,9⟩ (t 25) with | .ok p => p.original | _ => 0
  match BookPointClaims.checkRight (on presentN) volume cut with
  | .ok (phase,why) =>
    let miss := why.contains .absent
    let less := why.contains .insufficient
    one [bit (phase == .reviewed),bit miss,bit less,if miss then volume else if less then volume-capN else 0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let presentN := ev.history.2.getD 0 0
  let volume := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if cut<7 then one [0,0,0,0] else
  let avail := (10000-1000)*presentN
  one [1,1-presentN,bit (presentN==1 && avail<volume),volume-avail]

def balance (ev : Input) (sheet : Record) : Bool :=
  let volume := ev.history.2.getD 1 0
  match sheet with
  | [reviewed,absentN,shortN,missing] =>
    shortN+absentN≤reviewed && (missing>0)==(shortN+absentN>0) && missing≤volume
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,1,1000]],[[1,0,0,0]],[[1,0,1,1]],[[1,0,1,1000]],[[0,0,0,0]],[[1,1,0,10000]],[[0,0,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P190

namespace P191
/- 4.11/3 · 237:5 · Obligations.ClaimTransfer.Warranty.lossLimitedToAdditionalCost
Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Расходы из-за недействительности
Сарбаш о возмещении. Реконструкция приращения без повторного возмещения.
По той же продаже установлена недействительность X, к возврату вся цена. Расход понесён 15, выписка о нём поступает 23. Засчитывается часть, вошедшая в возврат.
Поля фактов · costN:расход;usual:без нарушения;included:в возврате;seen:известно по;own:та же причина
Поля ведомости · back:возврат;extra:убытки;total:всего
Расход 120 даёт дополнительно 50. До появления выписки и при другой причине сумма не включена.
Реконструированы причинность и покрытие по одной статье, нет оценки вероятности иного сценария. -/
def docketKey : String := "Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Расходы из-за недействительности"

def inputs : List Input :=
  [hearing docketKey [120,50,20,1] 21 25 0,
   hearing docketKey [120,50,20,1] 21 22 0,
   hearing docketKey [120,50,20,1] 21 23 0,
   hearing docketKey [120,50,0,1] 21 25 0,
   hearing docketKey [120,100,20,1] 21 25 0,
   hearing docketKey [121,50,20,1] 21 25 0,
   hearing docketKey [120,50,20,0] 21 25 0,
   hearing docketKey [40,50,0,1] 21 25 0]

def actual (ev : Input) : Outcomes :=
  let costN := ev.history.2.getD 0 0
  let usual := ev.history.2.getD 1 0
  let included := ev.history.2.getD 2 0
  let own := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let x : Loss String String := ⟨.invalid (if on own then "X" else "Y"),right.claim.item,t 23,costN,usual,included⟩
  let terms := {refund with losses := [⟨right.claim.id,"расход",t 15,x⟩]}
  match (sale 1000 true).recovery terms (t 21) (t seen) with
  | .ok r => one [r.returnDue,r.lossDue,r.returnDue+r.lossDue]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let costN := ev.history.2.getD 0 0
  let usual := ev.history.2.getD 1 0
  let included := ev.history.2.getD 2 0
  let own := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let delta := if seen≥23 && own==1 then costN-(usual+included) else 0
  one [7000,delta,7000+delta]

def balance (ev : Input) (sheet : Record) : Bool :=
  let costN := ev.history.2.getD 0 0
  let usual := ev.history.2.getD 1 0
  match sheet with
  | [back,extra,total] =>
    back+extra==total && extra≤costN-usual && back==7000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,3,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[7000,50,7050]],[[7000,0,7000]],[[7000,50,7050]],[[7000,70,7070]],[[7000,0,7000]],[[7000,51,7051]],[[7000,0,7000]],[[7000,0,7000]]] := by
  rw [trial.replay checked]
  rfl

theorem limit (x : Loss String String) : x.increment ≤ x.actual - x.withoutBreach := lossLimitedToAdditionalCost x
end P191

namespace P192
/- 4.11/4 · 237:33 · Obligations.Audit.AssignmentRiskConsistency.payment_risk
Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Платёж второму покупателю при двух уступках
Сарбаш о конкурирующих уступках. Выписка о знании полна в пределах опыта, распределение риска без оценки размера убытков.
Первый переход 7 фонду, второй договор с банком с датой 8. Платёж 12. Знание цедента с 9 доказано 13, банка с указанного дня доказано 15.
Поля фактов · bank:платёж банку;aware:банк знал с;seen:известно по;own:доказательство о нашем праве;cash:сумма
Поля ведомости · atRisk:объём спорного платежа;oldN:риск продавца;newN:риск банка;firstN:первый фонд
При платеже второму получателю ровно в момент знания риск отмечен у обоих. Знание на день позже сохраняет только риск продавца.
Отсутствие риска по доступным материалам не доказывает незнание. Защита должника и возмещение рассматриваются отдельно. -/
def docketKey : String := "Требование по автомобилю А номиналом 10000 продано за 7000. На момент уступки, день 7, учитываются только более ранние погашения. Каждый опыт явно задаёт журнал соответствующего дела. · Платёж второму покупателю при двух уступках"

def inputs : List Input :=
  [hearing docketKey [1,12,1,300] 12 15 0,
   hearing docketKey [0,12,1,300] 12 15 0,
   hearing docketKey [1,13,1,300] 12 15 0,
   hearing docketKey [1,11,1,300] 12 15 0,
   hearing docketKey [1,12,1,300] 12 14 0,
   hearing docketKey [1,12,1,300] 12 12 0,
   hearing docketKey [1,12,0,300] 12 15 0,
   hearing docketKey [1,12,1,200] 12 15 0]

def actual (ev : Input) : Outcomes :=
  let bank := ev.history.2.getD 0 0
  let aware := ev.history.2.getD 1 0
  let own := ev.history.2.getD 2 0
  let cash := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  let old := b.contract.assignor
  let id := right.claim.id
  let c := {b.contract with id := "Б",assignee := "банк",closing := .underContract (.notBefore (t 8))}
  let f : Bargain.Facts String String String := {completeThrough := t 25,declarations := [⟨c.id,c.version,c.document,.contract,old,"банк",t 5⟩,⟨c.id,c.version,c.document,.contract,"банк",old,t 5⟩]}
  let rival := {b with contract := c,facts := f}
  let wire := Entry.mk id "П" (t 12) (Posting.pay (Key := String) ⟨right.claim.debtor,if on bank then "банк" else b.contract.assignee,right.claim.item,cash,false⟩)
  let race : Priority.Race String String String := ⟨right,{b.history with payments := [wire],notices := []},[rival,b]⟩
  let ks : List (Priority.Knowledge String String) := [⟨id,b.contract.id,old,.knew,t 9,t 13⟩,⟨if on own then id else "чужое",b.contract.id,"банк",.shouldHaveKnown,t aware,t 15⟩]
  match race.atTime (t 12) (t seen),race.riskAt "П" ks (t 12) (t 12) (t seen) with
  | .ok ⟨some w,_⟩,.ok risk =>
    let win := bit (w.recipient == b.contract.assignee && w.units==10000)
    match risk with
    | none => one [0,0,0,win]
    | some r => one [r.amountPaid,bit r.assignorBears,bit r.recipientBears,win]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let bank := ev.history.2.getD 0 0
  let aware := ev.history.2.getD 1 0
  let own := ev.history.2.getD 2 0
  let cash := ev.history.2.getD 3 0
  let seen := ev.knownThrough.day
  one [bank*cash,bank * bit (seen≥13),bank*own*bit (seen≥15 && aware≤12),bit (7<8)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let bank := ev.history.2.getD 0 0
  let aware := ev.history.2.getD 1 0
  let cash := ev.history.2.getD 3 0
  match sheet with
  | [atRisk,oldN,newN,firstN] =>
    firstN==1 && atRisk≤cash && oldN≤bank && newN≤bank && (newN==0 || aware≤12)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[300,1,1,1]],[[0,0,0,1]],[[300,1,0,1]],[[300,1,1,1]],[[300,1,0,1]],[[300,0,0,1]],[[300,1,0,1]],[[200,1,1,1]]] := by
  rw [trial.replay checked]
  rfl
end P192

end Obligations.Audit.Trial272.Seller
