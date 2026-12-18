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

/- Состав задан до вывода о прекращении. При присоединении продолжающий
подрядчик — правопреемник, его нет в списке присоединяющихся. -/
def composition (byJoining includeFund : Bool) : Confusion.Union String :=
  let base := if byJoining then accession else u
  {base with predecessors := base.predecessors ++ if includeFund then [fund] else []}

def unionAt (byJoining includeFund : Bool) (reg : Nat) : Confusion.Union String :=
  let fact := if reg==2 then Statutory.Evidence.pending
              else Statutory.Evidence.decided (reg==1) (t 15)
  {composition byJoining includeFund with registration := ⟨t 12,fact⟩}

structure Reorganization where
  byJoining : Bool
  included : Bool
  reg : Nat
  cut : Moment
  seen : Moment
  deriving DecidableEq

/-- Рассматривается уже совершённая уступка. Последующих операций
по счёту до дня 40 нет. Нельзя читать данные будущего среза. -/
def eventData (ev : Input) : Option Reorganization := do
  let [a,b,c] := ev.history.2 | none
  guard (ev.history.1 == docketKey && ev.reading==0 && a ≤ 1 && b ≤ 1 && c ≤ 2)
  guard (!ev.cut.before (t 10) && !(t 40).before ev.cut && !ev.knownThrough.before ev.cut)
  return ⟨on a,on b,c,ev.cut,ev.knownThrough⟩

/-- Доли до даты регистрации читаются из самой цепочки. Начиная с момента
регистрации используется её результат и книга по состоянию на дату оценки. -/
def evaluate (f : Reorganization) : Except Confusion.Issue Record := do
  let price := part fund
  if f.cut.before (t 12) then
    let ledger ← (price.chain.atTime f.cut).mapError Confusion.Issue.title
    let s := ledger.account
    return [0,0,s.remaining,bit (s.holderBalance > 0) + bit (s.retained > 0)]
  let e := unionAt f.byJoining f.included f.reg
  let done ← e.atRegistration price f.seen
  -- Книга регистрации заканчивается датой регистрации. Для следующего
  -- среза заново извлекаем исполнение из той же цепочки, сохраняя все
  -- записи о прекращении долей, установленные при регистрации.
  let (_,duty) ← (price.snapshot f.cut).mapError Confusion.Issue.title
  let fresh := {done.book with duties := [duty]}
  let due ← (fresh.remaining price.price.target f.cut f.seen).mapError Confusion.Issue.history
  return [0,done.extinguished,due,done.shares.length]

def actual (ev : Input) : Outcomes :=
  match eventData ev with
  | none => one [2,0,0,0]
  | some f =>
    match evaluate f with
    | .ok row => one row
    | .error .evidence => one [1,0,0,0]
    | .error _ => []

/-- Отдельное основание. Право фонда в 75000 сохраняется тогда,
когда он не участвовал. Сначала исключается совпадение по времени,
затем учитываются две доли по составу. -/
def separate (ev : Input) : Outcomes :=
  match eventData ev with
  | none => one [2,0,0,0]
  | some f =>
    if f.cut.day<12 then one [0,0,100000,2]
    else if f.seen.day<15 || f.reg==2 then one [1,0,0,0]
    else if f.reg==0 then one [0,0,100000,2]
    else
      let keeps := if f.included then 0 else 75000
      one [0,(120000-20000)-keeps,keeps,bit (keeps>0)]

def balance (ev : Input) (sheet : Record) : Bool :=
  match eventData ev,sheet with
  | some f,[gap,closed,due,shares] =>
    let notKnown := !f.cut.before (t 12) && (f.seen.before (t 15) || f.reg==2)
    let happened := !f.cut.before (t 12) && !notKnown && f.reg==1
    if notKnown then gap==1 && closed+due+shares==0
    else gap==0 && closed+due==100000 &&
      ((shares==0)==(due==0)) && ((shares==2)==(closed==0)) &&
      ((closed>0)==happened) && ((due==0)==(happened && f.included)) &&
      (shares != 1 || (closed==25000 && due==75000))
  | _,_ => false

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
