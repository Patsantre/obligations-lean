import Audit.Trial272.Kernel
import Audit.AssignmentNoticeConsistency
import Audit.BookCostsBalance
import Audit.BookCostsTests
import Audit.BookLettersTests
import Audit.BookPointClaimsTitle
import Audit.CessionAdmissionConsistency

namespace Obligations.Audit.Trial272.Title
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

namespace P163
/- 4.1/1 · 208:35 · Obligations.Audit.BookPointClaims.sources
Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Договорная передача и наследование одного остатка
Сарбаш. Правопреемство в силу закона и соглашение являются альтернативными основаниями.
До дня 5 в счёт долга 100 уплачено 30. Первая подпись нужна в договорном сценарии. Второй факт в двух историях означает соответственно подпись приобретателя и принятие наследства единственным наследником при открытом наследстве.
Поля фактов · sign:подпись цедента;accept:принятие в соответствующей ветви;paid:уплата до перехода;cut:день
Поля ведомости · contract:кому по сделке;law:кому по закону;left:остаток;agree:одно лицо
Без подписи цедента при принятии имущества наследник получает остаток, а договорная ветвь не передаёт его. До даты перехода и при полном погашении право не меняется.
Установление самого наследственного статуса отдельно предполагается. Код 3 при нуле — технический последний держатель, требовать нечего. -/
def docketKey : String := "Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Договорная передача и наследование одного остатка"

def inputs : List Input :=
  [hearing docketKey [1,1,30] 5 10 0,
   hearing docketKey [0,1,30] 5 10 0,
   hearing docketKey [1,0,30] 5 10 0,
   hearing docketKey [0,0,30] 5 10 0,
   hearing docketKey [0,1,30] 4 10 0,
   hearing docketKey [0,1,100] 5 10 0,
   hearing docketKey [1,1,0] 5 10 0]

def actual (ev : Input) : Outcomes :=
  let sign := ev.history.2.getD 0 0
  let accept := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let f := debtFile true paid
  let a := {f with proposal := {f.proposal with route := .agreement (on sign) (on accept)}}
  let b := {f with proposal := {f.proposal with route := .byLaw .succession (on accept)}}
  match a.atTime ⟨cut,0⟩,b.atTime ⟨cut,0⟩ with
  | .ok x,.ok y => if x.remaining==y.remaining then one [x.holder,y.holder,x.remaining,bit (x.holder==y.holder)] else []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let sign := ev.history.2.getD 0 0
  let accept := ev.history.2.getD 1 0
  let paid := ev.history.2.getD 2 0
  let cut := ev.cut.day
  let r := accept*bit (cut≥5 && paid<100)
  one [3+3*sign*r,3+3*r,100-paid,bit (sign==1 || r==0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let paid := ev.history.2.getD 2 0
  match sheet with
  | [contract,law,left,agree] =>
    left+paid==100 && agree==bit (contract==law) && contract≤law
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[6,6,70,1]],[[3,6,70,0]],[[3,3,70,1]],[[3,3,70,1]],[[3,3,70,1]],[[3,3,0,1]],[[6,6,100,1]]] := by
  rw [trial.replay checked]
  rfl
end P163

namespace P164
/- 4.1/2 · 210:8 · Obligations.Audit.CessionAdmissionConsistency.monetary_title
Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Денежная цессия и запрет в основном соглашении
Сарбаш, денежное требование и договорное обязательство цедента. Законный запрет выделен отдельно в профиле книги.
Кредиторы подписали сделку на весь денежный остаток. Согласие 0 нет, иначе день. Контрольный запрет закона задан независимо от договорного. Санкции по договору не предрешены.
Поля фактов · ban:оговорка;consentDay:согласие в день;lawBan:прямой запрет;paid:уплата
Поля ведомости · holder:держатель;amount:сумма;breach:нарушена оговорка;met:условия соблюдены
Без согласия переход к 6 сохраняется при нарушении оговорки. Согласие после дня 5 не отменяет нарушение на дату сделки. Прямой запрет меняет титул.
Из признака нарушения не следует присуждение убытков. Личная связь и особые категории требуют самостоятельного входа. -/
def docketKey : String := "Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Денежная цессия и запрет в основном соглашении"

def inputs : List Input :=
  [hearing docketKey [1,0,0,0] 8 8 0,
   hearing docketKey [1,5,0,0] 8 8 0,
   hearing docketKey [1,6,0,0] 8 8 0,
   hearing docketKey [0,0,0,0] 8 8 0,
   hearing docketKey [0,0,1,0] 8 8 0,
   hearing docketKey [1,0,0,30] 8 8 0]

def actual (ev : Input) : Outcomes :=
  let ban := ev.history.2.getD 0 0
  let consentDay := ev.history.2.getD 1 0
  let lawBan := ev.history.2.getD 2 0
  let paid := ev.history.2.getD 3 0
  let raw := debtFile true paid
  let f := {raw with proposal := {raw.proposal with consent := if consentDay==0 then none else some ⟨5,2,6,⟨consentDay,0⟩⟩}, terms := {assignmentForbidden := on lawBan}}
  let c : Admission.Case Nat Nat Nat := {ledger := f,covenant := if on ban then .prohibition else .none}
  match c.review ⟨8,0⟩,c.fileThrough ⟨8,0⟩ ⟨8,0⟩ with
  | .ok r,.ok l =>
    match l.atTime ⟨8,0⟩ with
    | .ok s => one [s.holder,s.holderBalance,bit r.covenantBroken,bit r.approvalsAndCovenantsMet]
    | _ => []
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let ban := ev.history.2.getD 0 0
  let consentDay := ev.history.2.getD 1 0
  let lawBan := ev.history.2.getD 2 0
  let paid := ev.history.2.getD 3 0
  let broken := ban*bit (consentDay==0 || consentDay>5)
  one [6-3*lawBan,100-paid,broken,(1-lawBan)*(1-broken)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let lawBan := ev.history.2.getD 2 0
  let paid := ev.history.2.getD 3 0
  match sheet with
  | [holder,amount,breach,met] =>
    amount+paid==100 && met*breach==0 && (lawBan==0 || holder==3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[6,100,1,0]],[[6,100,0,1]],[[6,100,1,0]],[[6,100,0,1]],[[3,100,0,0]],[[6,70,1,0]]] := by
  rw [trial.replay checked]
  rfl
end P164

namespace P165
/- 4.1/3 · 213:9 · Obligations.Audit.AssignmentNoticeConsistency.last_advice
Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Адресат по цепочке арендодатель→фонд→C
Сарбаш о последнем сообщённом переходе. Право дождаться доказательств рассматривается наряду с адресатом.
Из расчётов фонда в гл. 3 получен ущерб 10000. Первая уступка в 6.9, вторая в 7.0. Письма исходят от соответствующих цедентов. Обе даты доставки установлены.
Поля фактов · firstDay:первое письмо;secondDay:второе письмо;cut:день
Поля ведомости · payee:1 арендодатель 2 фонд 3 C;proof:можно ждать доказательств;holder:держатель права;left:сумма
К моменту второго перехода право принадлежит C. Сначала платить могут прежним адресатам. После второго письма при отсутствии первого остаётся запрос о цепочке.
Указанный адресат и титул не тождественны. Фактическое исполнение и последующая передача платежа не предполагаются. -/
def docketKey : String := "Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Адресат по цепочке арендодатель→фонд→C"

def inputs : List Input :=
  [hearing docketKey [8,10] 10 12 0,
   hearing docketKey [8,10] 9 12 0,
   hearing docketKey [8,10] 7 12 0,
   hearing docketKey [11,10] 10 12 0,
   hearing docketKey [11,8] 10 12 0,
   hearing docketKey [8,11] 10 12 0,
   hearing docketKey [11,11] 10 12 0]

def actual (ev : Input) : Outcomes :=
  let firstDay := ev.history.2.getD 0 0
  let secondDay := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let c := BookLetters.chain true true
  let first := BookLetters.msg BookLetters.first firstDay true
  let second := BookLetters.msg BookLetters.second secondDay true
  let f := {c with base := {c.base with notices := [first,second]}}
  let idOf := fun (name : String) => if name=="арендодатель" then 1 else if name=="фонд" then 2 else if name=="C" then 3 else 9
  match f.adviceAt ⟨cut,0⟩,f.atTime ⟨cut,0⟩ with
  | .ok a,.ok s => one [idOf a.notifiedPayee,bit a.mayAwaitProof,idOf s.account.holder,s.account.remaining]
  | _,_ => []

def separate (ev : Input) : Outcomes :=
  let firstDay := ev.history.2.getD 0 0
  let secondDay := ev.history.2.getD 1 0
  let cut := ev.cut.day
  one [if cut≥secondDay then 3 else if cut≥firstDay then 2 else 1,bit (secondDay≤cut && cut<firstDay),3,10000]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [payee,proof,holder,left] =>
    payee≤holder && left==10000 && (proof==0 || payee==3)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[3,0,3,10000]],[[2,0,3,10000]],[[1,0,3,10000]],[[3,1,3,10000]],[[3,1,3,10000]],[[2,0,3,10000]],[[1,0,3,10000]]] := by
  rw [trial.replay checked]
  rfl
end P165

namespace P166
/- 4.1/4 · 213:43 · Obligations.Audit.BookCosts.outstanding
Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Дополнительные расходы арендатора на исполнение
Сарбаш о необходимых расходах и солидарности. Постатейный и совокупный расчёты — две реконструкции. Отдельный профиль поздней практики Plenum18.
Без согласия арендатора уступлен остаток ущерба. Новые затраты 80 и переменная вторая сумма, обычные 20 и 40. Оба расхода необходимы и обусловлены уступкой. У плательщика подтверждены два аванса.
Поля фактов · actualB:вторая затрата;old:внёс цедент;nextN:внёс новый;person:гражданин;mode:1 позднее прочтение
Поля ведомости · basis:0 вне 1 основная 2 поздняя;perItem:остаток по статьям;net:остаток общий;more:излишек по статьям;over:общий излишек
Увеличение 60 при экономии 30 после авансов 15 оставляет 45 или 15. После авансов 70 оба остатка нулевые, но излишки 10 и 40. Для негражданина отдельно включается поздняя ветвь.
Вне применимости правило не решает судьбу внесённых авансов. Перечень сопоставимых статей и обязательность аванса у автора не заданы универсально. -/
def docketKey : String := "Для сделки с номером 5 на день 5 лицо 2 должно 3 по требованию 1 в единицах 4, новый кредитор 6. Отдельно используется выписка по аренде и ущербу из главы 3 · Дополнительные расходы арендатора на исполнение"

def inputs : List Input :=
  [hearing docketKey [10,10,5,1] 10 10 0,
   hearing docketKey [40,10,5,1] 10 10 0,
   hearing docketKey [10,40,5,1] 10 10 0,
   hearing docketKey [10,40,30,1] 10 10 0,
   hearing docketKey [10,10,5,0] 10 10 0,
   hearing docketKey [10,10,5,0] 10 10 1,
   hearing docketKey [45,10,5,1] 10 10 0]

def actual (ev : Input) : Outcomes :=
  let actualB := ev.history.2.getD 0 0
  let old := ev.history.2.getD 1 0
  let nextN := ev.history.2.getD 2 0
  let person := ev.history.2.getD 3 0
  let mode := ev.reading
  let x : BookCosts.Expense := ⟨80,20⟩
  let y : BookCosts.Expense := ⟨actualB,40⟩
  let c := BookCosts.costs (on person) (on mode) x y old nextN
  match c.atTime ClaimTransferExamples.lease ⟨10,0⟩ with
  | .ok a =>
    let k := match a.basis with | .outsideParagraph => 0 | .article382 => 1 | .plenum18 => 2
    let b := BookCosts.ledger (BookCosts.net [x,y]) old nextN
    if k==0 then one [0,0,0,0,0] else one [k,a.solidary.remaining,b.solidary.remaining,a.excess,b.excess]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let actualB := ev.history.2.getD 0 0
  let old := ev.history.2.getD 1 0
  let nextN := ev.history.2.getD 2 0
  let person := ev.history.2.getD 3 0
  let mode := ev.reading
  let a := 60+(actualB-40)
  let b := 20+actualB
  let p := old+nextN
  if person+mode==0 then one [0,0,0,0,0] else one [if on person then 1 else 2,a-p,b-p,p-a,p-b]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [_,perItem,net,more,over] =>
    net≤perItem && more≤over && more*perItem==0 && net*over==0
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[1,45,15,0,0]],[[1,45,45,0,0]],[[1,15,0,0,15]],[[1,0,0,10,40]],[[0,0,0,0,0]],[[2,45,15,0,0]],[[1,50,50,0,0]]] := by
  rw [trial.replay checked]
  rfl
end P166

end Obligations.Audit.Trial272.Title
