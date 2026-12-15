import Lean.Elab.Command
import Audit.BookOrderMixedInterUniversal
import Audit.BookOrderMixedStageTests
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)

namespace ExamplesPay
open ChargeTests BookSanctionTests
open BatchLiabilityTests (seen first)
open BatchSettlementTests (start pay)
set_option maxHeartbeats 8000000
def ticket (id amount : Nat) : Ticket String :=
  ⟨id,⟨⟨3,0⟩,pay (.atPayment .first) amount⟩⟩
def big := ticket 10 800
def little := ticket 11 400
def decl := decision "А" ⟨3,0⟩ ⟨1,0⟩
def totalFor (n : Nat) (rs : Lines String) :=
  BatchPayments.sum (fun z => if z.1.number == n then z.2.1.total else 0) rs
def amounts (rs : Lines String) (z : Setoff.Result String) :=
  (totalFor 10 rs,totalFor 11 rs,z.applied "А")
def trial (tickets : Queue String) (x y z : Event) (test : Test String) :=
  TimedReplay.query [first] seen start tickets (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun k : Bool => if k then prior x y else prior y z)
    [()] [true,false] test
def orders :=
  let a := point big
  let b := point little
  [(decl,a,b,(700,0,300)),(decl,b,a,(300,400,300)),(a,decl,b,(800,0,200)),
   (a,b,decl,(800,200,0)),(b,decl,a,(300,400,300)),(b,a,decl,(600,400,0))]
run_cmd do
  for (x,y,z,got) in orders do
    let correct := fun rs v => amounts rs v == got
    unless trial [big,little] x y z correct == some true do
      throwError "Пропущено распределение {repr got}"
    unless trial [little,big] x y z (fun rs v => !(correct rs v)) == some false do
      throwError "Лишний исход для {repr got}"
    unless trial [little,big] x y z correct == some true do
      throwError "Исход зависит от порядка загрузки {repr got}"
  let valid := trial [big,little] decl (point big) (point little)
  let bad := fun xs => trial xs decl (point big) (point little) (fun _ _ => true)
  let future := {big with payment := {big.payment with stamp := ⟨8,0⟩}}
  unless bad [big,big] == some false && bad [big,{little with number := 10}] == some false &&
      bad [future] == some false do throwError "Повтор или платёж после среза"
  unless valid (fun rs _ => BatchPayments.sum (fun z => z.2.2 .unapplied) rs == 500) == some true do
    throwError "Неверная нераспределённая сумма"
  unless Interleave.query [first] seen start [big,little] (eventFile policy Cases.d true true).journal
      (receipts true) one (fun _ _ => true) (fun _ : Unit => constant true) [()] [()] (fun _ _ => true) == some false do
    throwError "Неточная хронология принята за подтверждённую"
  Lean.logInfo "Все шесть порядков платежей и зачёта, повторная загрузка, дубликаты, срез и остаток"

def shared (ns : Notices String) (ps : Queue String) (view : Lines String → Setoff.Result String →
    Unit → Except Unit Nat) :=
  TimedReplay.robust ns seen start ps [()] view (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => constant true) [()] [()]

def report (rs : Lines String) (out : Setoff.Result String) (_ : Unit) : Except Unit Nat :=
  .ok (BatchPayments.sum (fun z => z.2.1.total) rs + out.applied "А")

def share (_ : Lines String) (out : Setoff.Result String) (_ : Unit) : Except Unit Nat :=
  .ok (out.applied "А")

run_cmd do
  let pending := {BatchLiabilityTests.first with validDeclaration := .pending}
  let over := ticket 10 1100
  let anyOk := TimedReplay.query [pending] seen start [over]
    (eventFile policy Cases.d true true).journal (receipts true) one (fun _ _ => true)
    (fun _ : Unit => constant true) [()] [()] (fun _ _ => true)
  unless anyOk == some true && shared [pending] [over] report == some false do
    throwError "Успешная очередность скрыла отсутствие доказательства в другой"
  unless shared [first] [big] report == some true && shared [first] [big] share == some false do
    throwError "Общая сумма и доля зачёта"
  unless shared [first] [big] (fun _ _ _ => .error ()) == some false do
    throwError "Ошибка чтения не должна давать согласие"
  Lean.logInfo "Проверены общий итог, расхождение сумм зачёта, ошибка чтения и недостающий факт"


run_cmd do
  let old := BatchSettlementTests.line 800 0 200 1000 0
  let raw := write start big.payment old
  let other : Ticket String := ⟨13,⟨⟨3,0⟩,pay (.atPayment .second) 100⟩⟩
  let blocked := TimedReplay.query [first] seen raw [other] (eventFile policy Cases.d true true).journal
      (receipts true) one (fun _ _ => true) (fun _ : Unit => prior (point other) decl)
      [()] [()] (fun _ _ => true)
  unless blocked == some false do throwError "Чужая метка скрыла неупорядоченный платёж"
  let unrelated := write start other.payment (BatchSettlementTests.line 0 100 1000 900 0)
  let ok := TimedReplay.query [first] seen unrelated [big] (eventFile policy Cases.d true true).journal
      (receipts true) one (fun _ _ => true) (fun _ : Unit => prior (point big) decl)
      [()] [()] (fun _ v => v.applied "А" == 200)
  unless ok == some true do throwError "Самостоятельный долг изменил очерёдность"
  Lean.logInfo "Различены предшествующий платёж без номера по тому же долгу и операция по другому долгу"

end ExamplesPay

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
