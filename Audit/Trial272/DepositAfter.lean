import Audit.Trial272.Kernel
import Audit.BookLodgeTraceConsequences

namespace Obligations.Audit.Trial272.DepositAfter
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

open Deposit BookLodgeTrace
def file (n routeCode notice day : Nat) : BookLodgeTrace.File :=
  let events : Rows :=
    (if on notice then [(6,.notifyCreditor)] else []) ++
    (if routeCode == 1 then [(7,.creditorAsks),(8,.payCreditor)] else [(7,.debtorAsks),(8,.refundDebtor)])
  let facts : Obstacles := ⟨true,true,false,false,false,false⟩
  ⟨.court true,.legal facts,5,n,events.filter (fun e => e.1 ≤ day),day,7⟩

namespace P076
/- 2.24/2 · 108:23 · Obligations.Audit.BookLodgeTrace.effects
10 вносит в компетентный суд в день 5 из-за отсутствия 20 и его представителя. При наличии уведомление в день 6. Заявление в день 7 и выдача в день 8. Учитываются события не позже среза · Исполнение, уведомление и доход при выдаче из судебного депозита
Основной режим внесения по книге. 0 предложение Сарбаша о доходе, 1 ограниченное правило проекта, не присуждающее здесь доход кредитору.
Внесено 100. Код 1 обращается 20 и получает деньги, 0 возвращает 10. Задан доход 7. Нулевой адресат означает отсутствие назначения дохода в этом режиме на дату среза.
Поля фактов · flow:путь выдачи;notice:уведомили;cut:день;mode:доход
Поля ведомости · credit:учтено;informed:уведомление;payee:адресат дохода;income:выдан доход;paidOut:выдана сумма
Ни уведомление, ни просьба сами по себе не меняют учёт 100. Возврат снимает его. Вопрос, кому отдавать доход, меняет только распределение 7.
Предложение автора не выдано за действующую норму. Спор о приоритете двух заявлений не включён. -/
def docketKey : String := "10 вносит в компетентный суд в день 5 из-за отсутствия 20 и его представителя. При наличии уведомление в день 6. Заявление в день 7 и выдача в день 8. Учитываются события не позже среза · Исполнение, уведомление и доход при выдаче из судебного депозита"

def inputs : List Input :=
  [hearing docketKey [1,1] 8 20 0,
   hearing docketKey [1,1] 7 20 0,
   hearing docketKey [1,1] 5 20 0,
   hearing docketKey [1,0] 8 20 0,
   hearing docketKey [0,1] 8 20 0,
   hearing docketKey [0,1] 7 20 0,
   hearing docketKey [1,1] 8 20 1,
   hearing docketKey [0,1] 8 20 1]

def actual (ev : Input) : Outcomes :=
  let flow := ev.history.2.getD 0 0
  let notice := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let mode := ev.reading
  let f := file 100 flow notice cut
  match calculate f with
  | none => []
  | some q =>
    let y := q.incomePaidTo cut f.yield (if mode == 0 then .sarbashProposal else .legalRule)
    let p := y.elim 0 (fun a => if a.1 == .creditor then 20 else 10)
    let released := state q == .collected || state q == .returned
    one [q.credited cut,bit q.notified,p,y.elim 0 Prod.snd,if released then q.principal else 0]

def separate (ev : Input) : Outcomes :=
  let flow := ev.history.2.getD 0 0
  let notice := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let seen := ev.knownThrough.day
  let mode := ev.reading
  let seen := notice*bit (cut ≥ 6)
  if cut < 8 then one [100,seen,0,0,0] else if flow == 0 then one [0,seen,10,7,100]
  else one [100,seen,20*(1-mode),7*(1-mode),100]

def balance (ev : Input) (sheet : Record) : Bool :=
  let notice := ev.history.2.getD 1 0
  match sheet with
  | [credit,informed,payee,income,paidOut] =>
    income == 7*bit (payee != 0) && informed ≤ notice && (payee == 0 || paidOut == 100) && (credit == 100 || payee == 10)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,5,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[100,1,20,7,100]],[[100,1,0,0,0]],[[100,0,0,0,0]],[[100,0,20,7,100]],[[0,1,10,7,100]],[[100,1,0,0,0]],[[100,1,0,0,100]],[[0,1,10,7,100]]] := by
  rw [trial.replay checked]
  rfl
end P076

namespace P077
/- 2.24/3 · 109:14 · Obligations.Audit.BookLodgeTrace.refund
10 вносит в компетентный суд в день 5 из-за отсутствия 20 и его представителя. При наличии уведомление в день 6. Заявление в день 7 и выдача в день 8. Учитываются события не позже среза · Возврат депозита по цене уже переданной вещи 7
Сарбаш, восстановление цены после возврата. Независимое прекращение взято как отдельное основание по гл. 6.
Цена 100, срок платежа 5. Путь 0 просит и получает обратно 10, 1 получает 20. Прощение при наличии вступает в силу в день 8 и относится к цене 7.
Поля фактов · flow:путь;forgiven:прощено;cut:дата
Поля ведомости · credit:учтено;price:требование 20;condition:своевременная оплата;holder:кредитор
Возврат, в отличие от просьбы, снимает эффект платежа и восстанавливает цену. Прощение устраняет её взыскание, не превращая возврат в своевременную оплату.
Другие платежи и основания прекращения исключены. Доказанность прощения задаётся как установленный факт. -/
def docketKey : String := "10 вносит в компетентный суд в день 5 из-за отсутствия 20 и его представителя. При наличии уведомление в день 6. Заявление в день 7 и выдача в день 8. Учитываются события не позже среза · Возврат депозита по цене уже переданной вещи 7"

def inputs : List Input :=
  [hearing docketKey [0,0] 8 20 0,
   hearing docketKey [0,0] 7 20 0,
   hearing docketKey [1,0] 8 20 0,
   hearing docketKey [0,1] 8 20 0,
   hearing docketKey [0,1] 7 20 0,
   hearing docketKey [0,0] 9 20 0]

def actual (ev : Input) : Outcomes :=
  let flow := ev.history.2.getD 0 0
  let forgiven := ev.history.2.getD 1 0
  let cut := ev.cut.day
  let f := file 100 flow 1 cut
  let s : Sale Nat Nat := ⟨20,10,7,100⟩
  match calculate f with
  | none => []
  | some q =>
    if h : q.principal ≤ s.priceRubles then
      let claim := q.priceClaim s h cut (on forgiven && cut ≥ 8)
      let n := match claim with | some ⟨_,_,.perform (.pay n)⟩ => n | _ => 0
      one [q.credited cut,n,bit (q.priceCondition s 5 cut),claim.elim 0 Obligation.creditor]
    else []

def separate (ev : Input) : Outcomes :=
  let flow := ev.history.2.getD 0 0
  let forgiven := ev.history.2.getD 1 0
  let cut := ev.cut.day
  if flow == 0 && cut ≥ 8 then one [0,100*(1-forgiven),0,20*(1-forgiven)]
  else one [100,0,1,0]

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [credit,price,condition,holder] =>
    credit==100*condition && credit+price ≤ 100 && holder*5==price
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,100,0,20]],[[100,0,1,0]],[[100,0,1,0]],[[0,0,0,0]],[[100,0,1,0]],[[0,100,0,20]]] := by
  rw [trial.replay checked]
  rfl
end P077

end Obligations.Audit.Trial272.DepositAfter
