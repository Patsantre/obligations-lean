import Audit.Trial272.Kernel
import Audit.BookProhibitTests
import Audit.BookUnionTests
import Obligations.ConfusionExamples
import Obligations.SetoffExamples

namespace Obligations.Audit.Trial272.Veto
open Surety (Moment)
open Obligations.Audit.Trial272
set_option maxRecDepth 12288
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false

namespace P258
/- 6.5/§ · 319:10 · Obligations.Audit.BookProhibit.veto
Запрет по закону или договору на одной паре требований
Сарбаш о запретах. При неполноте построены продолжения с двумя ответами на неизвестный вопрос.
Заказчик должен 120000, уплатил 30000 в день 16. Возврат аванса 70000 с 14. Заявление получено 18. Признак 2 означает, что действие соответствующего запрета не установлено.
Поля фактов · lawN:запрет по закону;pactN:запрет по договору
Поля ведомости · status:0 запрет 1 разрешено 2 открыто;activeN:аванс;passiveN:цена;used:зачтено
Достаточно одного установленного запрета при пробеле по другому. Две копии заявления не удваивают зачёт. При открытом вопросе возможны только 0 и 70000.
Обе ветви неизвестности получены новыми расчётами тех же остатков. Пилот 6.4 и 6.6 исследует другую историю уступки. -/
def docketKey : String := "Запрет по закону или договору на одной паре требований"

def inputs : List Input :=
  [hearing docketKey [1,2] 18 20 0,
   hearing docketKey [1,0] 18 20 0,
   hearing docketKey [1,1] 18 20 0,
   hearing docketKey [0,2] 18 20 0,
   hearing docketKey [0,0] 18 20 0,
   hearing docketKey [0,1] 18 20 0,
   hearing docketKey [2,2] 18 20 0,
   hearing docketKey [2,0] 18 20 0,
   hearing docketKey [2,1] 18 20 0]

open Setoff Discharge
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
def t (d : Nat) (order := 0) : Moment := ⟨d,order⟩
def yes := Evidence.decided true (t 1)
def no := Evidence.decided false (t 1)

def price : Security.Installments String String :=
  ⟨"оплата работ","заказчик","подрядчик",1,120000,[⟨10,120000⟩],by decide,[⟨16,30000⟩]⟩
def advance : Security.Installments String String :=
  ⟨"возврат аванса","подрядчик","заказчик",2,70000,[⟨14,70000⟩],by decide,[]⟩
def duty (contract : String) (d : Security.Installments String String) (late : Nat) : Duty String String :=
  ⟨{schedule := Delay.Schedule.ofInstallments contract "просрочка" d late (t 40)},true⟩
def contract := "договор подряда"
def counter := "другой договор"
def book : Book String String := {duties := [duty contract price 11,duty counter advance 15]}
def n : Notice String := {
  id := "заявление заказчика",active := Claim.ofInstallments counter "рубль" advance,
  passive := Claim.ofInstallments contract "рубль" price,declarant := price.debtor,recipient := price.creditor,
  delivery := .received 18}
def position (ns : List (Notice String)) (cut asOf : Moment) (b := book) := do
  let r ← evaluate b ns asOf
  let active ← r.book.remaining n.active.target cut asOf
  let passive ← r.book.remaining n.passive.target cut asOf
  return (active,passive,r.applied n.id)

def actual (ev : Input) : Outcomes :=
  let lawN := ev.history.2.getD 0 0
  let pactN := ev.history.2.getD 1 0
  let runOne := fun z =>
    let value := fun k => if k==2 then z else if k==1 then yes else no
    let msg := {n with prohibitions := [.statute "правило" (value lawN),.contract "условие" (value pactN)]}
    position [msg,msg] (t 18 24) (t 20 24)
  match runOne .pending with
  | .ok (a,b,x) => one [bit (x>0),a,b,x]
  | .error (.factNeeded _) =>
    match runOne yes,runOne no with
    | .ok (a,b,x),.ok (c,d,y) => [[2,a,b,x],[2,c,d,y]]
    | _,_ => []
  | _ => []

def separate (ev : Input) : Outcomes :=
  let lawN := ev.history.2.getD 0 0
  let pactN := ev.history.2.getD 1 0
  let full := [70000,120000-30000,0]
  let net := [0,120000-30000-70000,70000]
  if lawN==1 || pactN==1 then one (0::full) else
  if lawN+pactN>0 then [2::full,2::net] else one (1::net)

def balance (ev : Input) (sheet : Record) : Bool :=
  match sheet with
  | [status,activeN,passiveN,used] =>
    activeN+used==70000 && passiveN+used==90000 && (status==2 || (status==1)==(used>0))
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,70000,90000,0]],[[0,70000,90000,0]],[[0,70000,90000,0]],[[2,70000,90000,0],[2,0,20000,70000]],[[1,0,20000,70000]],[[0,70000,90000,0]],[[2,70000,90000,0],[2,0,20000,70000]],[[2,70000,90000,0],[2,0,20000,70000]],[[0,70000,90000,0]]] := by
  rw [trial.replay checked]
  rfl
end P258

namespace P260
/- 6.7/§ · 322:12 · Obligations.Audit.BookUnion.same
Совпадение у правопреемника только по оставшейся доле
Сарбаш о совпадении сторон. Переход части права до регистрации взят из модели главы 4.
Из цены 120000 оплачено 20000 в день 8, 75000 уступлено фонду 10. В реорганизации участвуют заказчик и подрядчик. Событие 12, запись известна 15. В расширенном составе также фонд.
Поля фактов · formN:0 слияние 1 присоединение;fundN:фонд участвует;yesN:регистрация подтверждена;seen:известно по
Поля ведомости · gapN:нет сведений;closed:прекращено;due:остаток;shares:число сохранившихся долей
Совпадение только с первоначальным кредитором прекращает 25000. Если участвует также фонд, остаток 75000 прекращается тоже.
До получения выписки нули означают отсутствие установленного расчёта, а не погашение 100000. -/
def docketKey : String := "Совпадение у правопреемника только по оставшейся доле"

def inputs : List Input :=
  [hearing docketKey [0,0,1] 12 15 0,
   hearing docketKey [0,1,1] 12 15 0,
   hearing docketKey [1,0,1] 12 15 0,
   hearing docketKey [0,0,0] 12 15 0,
   hearing docketKey [0,0,1] 12 14 0,
   hearing docketKey [0,1,0] 12 15 0,
   hearing docketKey [0,1,1] 12 16 0]

open Confusion ClaimTransfer
open Surety (Moment)
def t (day : Nat) (order := 0) : Moment := ⟨day,order⟩
def yes (day : Nat) := Statutory.Evidence.decided true (t day)
def old := "подрядчик"
def debtor := "заказчик"
def fund := "фонд"
def rub := Setoff.Subject.money "рубль"
def move (right fromP toP id : String) (day : Nat) : Proposal String String :=
  {id,move := ⟨right,debtor,fromP,toP,t day⟩,route := .agreement true true}
abbrev Wire := Entry String (Posting String String Setoff.Subject)
def cash (right id payer payee : String) (day units : Nat) : Wire :=
  ⟨right,id,t day,.pay ⟨payer,payee,rub,units,false⟩⟩
def part (who : String) : Principal String := {
  contract := "подряд",dueDay := 4,chain := {base := {
    claim := ⟨"цена",debtor,old,rub,120000,true,.ordinary⟩,opening := t 1,completeThrough := t 40,
    proposal := move "цена" old who "уступка" 10,scope := {principal := .amount 75000},
    payments := [cash "цена" "платёж" debtor old 8 20000]}}}
def united := "правопреемник"
def u : Confusion.Union String := ⟨"запись",.merger,[old,debtor],united,⟨t 12,yes 15⟩⟩
def registration (event : Confusion.Union String) (seen := 15) (c := part fund) := do
  let r ← event.atRegistration c (t seen)
  let bal ← (r.book.remaining c.price.target (t 12) (t seen)).mapError Confusion.Issue.history
  return (r.shares,r.extinguished,bal)
def allShares := {u with predecessors := [old,debtor,fund]}
def accession := {u with form := .accession,predecessors := [debtor],successor := old}

def actual (ev : Input) : Outcomes :=
  let formN := ev.history.2.getD 0 0
  let fundN := ev.history.2.getD 1 0
  let yesN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  let base := if formN==1 then accession else if on fundN then allShares else u
  let v := {base with registration := ⟨t 12,.decided (on yesN) (t 15)⟩}
  match registration v seen with
  | .ok (xs,ends,amt) => one [0,ends,amt,xs.length]
  | .error .evidence => one [1,0,0,0]
  | _ => []

def separate (ev : Input) : Outcomes :=
  let fundN := ev.history.2.getD 1 0
  let yesN := ev.history.2.getD 2 0
  let seen := ev.knownThrough.day
  if seen<15 then one [1,0,0,0] else
  let n := yesN*((120000-20000-75000)+75000*fundN)
  one [0,n,100000-n,2-yesN*(1+fundN)]

def balance (ev : Input) (sheet : Record) : Bool :=
  let fundN := ev.history.2.getD 1 0
  match sheet with
  | [gapN,closed,due,shares] =>
    closed+due==100000*(1-gapN) && (gapN==1 || (shares==0)==(due==0)) && (fundN==1 || closed≤25000)
  | _ => false

def trial : Trial := ⟨docketKey,inputs,4,actual,separate,balance⟩
theorem checked : trial.Checked := by
  refine ⟨by decide,⟨?_,?_⟩⟩
  · intro h; cases h
  · rfl
theorem verified : trial.Verified := trial.verify checked
theorem observed : trial.docket.map trial.applyRules = [[[0,25000,75000,1]],[[0,100000,0,0]],[[0,25000,75000,1]],[[0,0,100000,2]],[[1,0,0,0]],[[0,0,100000,2]],[[0,100000,0,0]]] := by
  rw [trial.replay checked]
  rfl

theorem unionCriterion (v : Confusion.Union String) (x y : String) (h : x ≠ y) :
    BookUnion.after v x = BookUnion.after v y ↔
      (x ∈ v.predecessors ∨ x=v.successor) ∧ (y ∈ v.predecessors ∨ y=v.successor) :=
  BookUnion.same v x y h
end P260

end Obligations.Audit.Trial272.Veto
