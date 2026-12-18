import Audit.Trial272.Kernel
import Obligations.Novation
import Obligations.NovationExamples

namespace Obligations.Audit.Trial272.RepairDebt
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Novation Discharge
open ClaimTransfer.Statutory (Evidence)
def t (day : Nat) (order := 0) : Surety.Moment := ⟨day,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)
abbrev Key := Target String String
def duty (k : Key) (units : Nat) (payments : List Delay.Entry := []) : Duty String String :=
  let ref := Damages.Ref.mk k.contract k.duty "просрочка" k.debtor k.creditor (t 7)
  ⟨{schedule := ⟨ref,t 1,units,[⟨t 7,units⟩],payments,t 40⟩},true⟩
def rent : Key := ⟨"аренда","плата","арендатор","арендодатель"⟩
def repair : Key := {rent with duty := "ремонт"}
def fine : Key := {rent with duty := "начисленная неустойка"}
def other : Key := {rent with duty := "расходы на охрану"}
def performed (k : Key) (id : String) (day : Nat) (part := Extent.whole) : Discharge.Record String String :=
  ⟨k,id,t day 20,part,yes,.performance yes yes⟩
def rentBook : Book String String :=
  {duties := [duty rent 100000 [⟨t 8,20000⟩], duty fine 6000, duty other 11000],
   records := [performed repair "акт приёмки" 18]}
def cash := Subject.money "RUB"
def deposit : Novation.Security String := ⟨"депозит",.deposit 50000,rent,rent.debtor,true,.whole⟩
def a : Deed String := {
  id := "соглашение о ремонте",signed := t 10,debtor := rent.debtor,creditor := rent.creditor,
  originals := [⟨rent,⟨cash,.lease⟩,.whole⟩],
  replacement := ⟨repair,⟨.work "ремонт помещения",.works⟩,1,false,t 19⟩,
  intent := .replace,debtorAssented := yes,creditorAssented := yes,form := yes,
  essentialTerms := yes,permittedByLawAndNature := yes,accrued := [⟨rent,fine,false,.whole⟩],
  securities := [deposit]}
def result (agreement := a) (day := 10) := agreement.apply rentBook (t day 24) (t 40)
def left (agreement : Deed String) (day : Nat) (key : Key) := do
  let r ← result agreement day
  r.book.remaining key r.cut r.asOf
def guarantee : Novation.Security String := ⟨"поручительство",.surety,rent,"банк",true,.whole⟩
def pledge : Novation.Security String := ⟨"залог",.pledge,rent,"залогодатель",true,.whole⟩
def assent : Consent String := ⟨guarantee.id,rent,repair,"банк",t 8,.decided true (t 8)⟩
def secured (consents : List (Consent String)) :=
  {a with securities := [guarantee,pledge],consents}
def instruments (consents : List (Consent String)) :=
  (result (secured consents)).map (fun r => r.carried.map (·.id))
def surety : Surety.Terms String String := {
  id := guarantee.id,debtor := rent.debtor,
  creditor := rent.creditor,surety := "банк",formation := .writtenAgreement,
  scope := .specified rent.duty,effectiveFrom := 1,totalPaymentLimit := some 50000}

namespace P261
/- 6.8/1 · 323:20 · Obligations.Novation.Deed.apply_certified
Аренда и замена оставшегося долга ремонтом
Сарбаш о новации. Раздельный учёт начисленной санкции соответствует параметрам модели.
Из 100000 уплачено 20000 в день 8. Соглашение подписано 10-го. Работа принята 18-го. Есть отдельное требование об охране и обеспечительный платёж.
Поля фактов · cut:день;formN:форма соблюдена;keepN:сохранён штраф;agree:согласие кредитора
Поля ведомости · replaced:замена;oldN:плата;ended:прекращено;job:требуется ремонт;pen:штраф;charge:охрана
Только с даты действительной замены списано ровно 80000. Приёмка снимает требование ремонта. Отдельная оговорка сохраняет 6000, охрана всегда остаётся.
Нельзя обобщать на сомнение между отступным и новацией. День 17 не меняет результата до акта приёмки. -/
def docketKey : String := "Аренда и замена оставшегося долга ремонтом"

def inputs : List Input :=
  [hearing docketKey [1,0,1] 10 40 0,
   hearing docketKey [1,0,1] 9 40 0,
   hearing docketKey [1,0,1] 18 40 0,
   hearing docketKey [1,0,1] 17 40 0,
   hearing docketKey [0,0,1] 10 40 0,
   hearing docketKey [1,1,1] 10 40 0,
   hearing docketKey [1,0,0] 10 40 0]

def actual (ev : Input) : Outcomes :=
  let formN := ev.history.2.getD 0 0
  let keepN := ev.history.2.getD 1 0
  let agree := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let doc := {a with form := if on formN then yes else no, accrued := [⟨rent,fine,on keepN,.whole⟩], creditorAssented := if on agree then yes else no}
  match result doc cut with
  | .error _ => []
  | .ok r =>
    let unpaid := fun k => r.book.remaining k r.cut r.asOf
    match unpaid rent,unpaid fine,unpaid other,r.replacementClaim with
    | .ok x,.ok y,.ok z,.ok demand =>
      one [bit (r.status == .replaced),x,((r.ended.filter (·.1 == rent)).map Prod.snd).foldl (· + ·) 0,bit demand.isSome,y,z]
    | _,_,_,_ => []

def separate (ev : Input) : Outcomes :=
  let formN := ev.history.2.getD 0 0
  let keepN := ev.history.2.getD 1 0
  let agree := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let ok := cut>=10 && formN*agree==1
  let x := if ok then 100000-20000 else 0
  one [bit ok,80000-x,x,bit (ok && cut<18),if ok && keepN==0 then 0 else 6000,11000]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [replaced,oldN,ended,job,pen,charge] =>
    oldN+ended+20000==100000 && job<=replaced && replaced*80000==ended && charge==11000 && pen<=6000
  | _ => false

def trial : Trial := ⟨docketKey,inputs,6,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,0,80000,1,0,11000]],[[0,80000,0,0,6000,11000]],[[1,0,80000,0,0,11000]],[[1,0,80000,1,0,11000]],[[0,80000,0,0,6000,11000]],[[1,0,80000,1,6000,11000]],[[0,80000,0,0,6000,11000]]] := by
  rw [trial.replay checked]
  rfl

theorem certificate (doc : Deed String) (day : Nat) (r : Novation.Result String)
    (h : result doc day = .ok r) : doc.Certified (t day 24) (t 40) r :=
  Deed.apply_certified doc rentBook _ _ r h
end P261

namespace P262
/- 6.8/2 · 324:25 · Obligations.Novation.thirdPartyWithoutConsent
Новый ремонт и согласие банка на перенос поручительства
Сарбаш о третьем лице. Остаток общего лимита рассчитан моделью главы 3.
На аренду выданы поручительство и залог третьего лица. Согласие может быть выдано на иную обязанность. Банк уже понёс 20000 по обеспеченному долгу из лимита 50000.
Поля фактов · present:есть документ;toRepair:адресован ремонту;whenN:действует с;explicitN:явное согласие;priorN:ранее уплачено
Поля ведомости · bank:банк связан ремонтом;capN:доступный предел;pledged:залог;former:банк связан прежней платой по перенесённым условиям
Предел переносится после адресного согласия к моменту замены. Согласие банка не переносит залог. При исчерпании лимита применение условий сохраняется без суммы.
Проверяются существование и границы обеспечения, без взыскания за ещё не просроченный ремонт. -/
def docketKey : String := "Новый ремонт и согласие банка на перенос поручительства"

def inputs : List Input :=
  [hearing docketKey [1,1,8,1,20000] 10 40 0,
   hearing docketKey [0,1,8,1,20000] 10 40 0,
   hearing docketKey [1,0,8,1,20000] 10 40 0,
   hearing docketKey [1,1,10,1,20000] 10 40 0,
   hearing docketKey [1,1,11,1,20000] 10 40 0,
   hearing docketKey [1,1,8,0,20000] 10 40 0,
   hearing docketKey [1,1,8,1,50000] 10 40 0]

def actual (ev : Input) : Outcomes :=
  let present := ev.history.2.getD 0 0
  let toRepair := ev.history.2.getD 1 0
  let whenN := ev.history.2.getD 2 0
  let explicitN := ev.history.2.getD 3 0
  let priorN := ev.history.2.getD 4 0
  let c := {assent with newDebt := if on toRepair then repair else other, effective := t whenN, expresslyAgreed := .decided (on explicitN) (t whenN)}
  match result (secured (if on present then [c] else [])) with
  | .error _ => []
  | .ok r =>
    let p := bit (r.carried.any (·.id == pledge.id))
    match r.suretyTerms surety with
    | none => one [0,0,p,0]
    | some q =>
      let applies := fun k => bit (q.selects k rent.debtor rent.creditor)
      let leftN := q.remainingLimit 10 [⟨rent.duty,8,.principal,priorN,some guarantee.id⟩]
      one [applies repair.duty,leftN.getD 0,p,applies rent.duty]

def separate (ev : Input) : Outcomes :=
  let present := ev.history.2.getD 0 0
  let toRepair := ev.history.2.getD 1 0
  let whenN := ev.history.2.getD 2 0
  let explicitN := ev.history.2.getD 3 0
  let priorN := ev.history.2.getD 4 0
  let valid := bit (whenN<=10) * present * toRepair * explicitN
  one [valid,(50000-priorN)*valid,0,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  let present := ev.history.2.getD 0 0
  let priorN := ev.history.2.getD 4 0
  match sheet with
  | [bank,capN,pledged,former] =>
    pledged+former==0 && capN+bank*priorN==50000*bank && bank<=present
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,30000,0,0]],[[0,0,0,0]],[[0,0,0,0]],[[1,30000,0,0]],[[0,0,0,0]],[[0,0,0,0]],[[1,0,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem withoutConsent : (secured []).continues guarantee (t 40) = .ok false ∧
    (secured []).continues pledge (t 40) = .ok false :=
  ⟨thirdPartyWithoutConsent _ _ _ (by decide) rfl,thirdPartyWithoutConsent _ _ _ (by decide) rfl⟩
end P262

end Obligations.Audit.Trial272.RepairDebt
