import Audit.BookOrderMixedStageInquiry
import Lean.Elab.Command
import Audit.BookOrderMixedStagePayments
import Audit.BookOrderMixedTests
import Audit.BatchTimelineTests
import Audit.BookOrderMixedStageModel
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Cases
open ChargeTests BookSanctionTests
open BatchLiabilityTests (barred seen notices)
open BatchSettlementTests (start)
set_option maxHeartbeats 6000000

def d : Observed := ⟨17,by decide⟩
def atSale (id : String) (cap : Nat) : Setoff.Notice String :=
  {BatchLiabilityTests.first with id,delivery := .received provedIV.effective.day,orderInDay := provedIV.effective.withinDay,limit := some cap}
def a := atSale "А" 300
def b := atSale "Б" 500
def decided (id : String) := decision id provedIV.effective ⟨1,0⟩
def order (i : Bool) :=
  if i then prior (decided "А") Examples.receipt
  else prior Examples.transfer (delivery "Б" provedIV.effective)

def trial (early : Bool) (ns : List (Setoff.Notice String)) (test : Response String → Bool) :=
  Mixed.audit (eventFile policy d true early).journal (receipts true) one (fun _ _ => true)
    (includeCheck start ns seen order test) [()] [none,some false,some true]

def sums (x y : Nat) := acceptResult (P := String) fun v =>
  v.applied "А" == x && v.applied "Б" == y && v.applied "В" == 0 &&
  v.entries.all fun m => decide (m.effective = ⟨1,0⟩ ∧ m.decision = provedIV.effective)

def paid (es : Payments String) :=
  Mixed.audit (eventFile policy d true true).journal (receipts true) one (fun _ _ => true)
    (includePayments notices seen (fun _ => 99) start es (fun _ : Unit => constant true))
    [()] [none,some ()]

run_cmd do
  for ns in [[a,b],[b,a],[b,barred,a,b]] do
    for early in [true,false] do
      unless trial early ns (sums 300 200) == some true do throwError "Исчезла первая очерёдность"
      unless trial early ns (sums 0 500) == some (!early) do throwError "Ошибочный приоритет"
      unless trial early ns (sums 300 500) == some false do throwError "Двойное использование 300"
  let unknown := {a with validDeclaration := .pending}
  let needs := fun y : Response String => match y with
    | .error (.factNeeded id) => id == "А"
    | _ => false
  unless trial true [unknown] needs == some true && trial true [unknown] (sums 0 0) == some false do
    throwError "Недоказанность заявления потеряна"
  let middle := BatchTimelineTests.middle
  unless paid [middle] == some true && paid [middle,middle] == some false do
    throwError "Журнал платежей"
  Lean.logInfo "Два порядка конкурирующих заявлений, копии, запрет, недоказанность и срезы платежа"

def amount (v : Setoff.Result String) (key : String) : Except Unit Nat := .ok (v.applied key)
def remaining (v : Setoff.Result String) (_ : Unit) :=
  v.remaining BatchLiabilityTests.query.key seen

def stable (early : Bool) :=
  robust ["А","Б"] amount start [a,b] seen (eventFile policy d true early).journal
    (receipts true) one (fun _ _ => true) order [()] [true,false]

theorem stable_exact (early : Bool) (f : Policy String) :
    stable early = some true ↔ JointlyRealizable (Proceedings.model ["А","Б"] amount start [a,b]
      seen (sample d true early) f one (fun _ _ => true) order) :=
  robust105 _ _ _ _ _ _ _ _ _ _ (sample_filed d true early f) [()] [true,false]
    (by intro i; cases i; simp) (by intro i; cases i <;> simp)

run_cmd do
  for early in [true,false] do
    unless stable early == some early do throwError "Ошибочный вывод о единственности объёмов"
    let total := robust [()] remaining start [a,b] seen (eventFile policy d true early).journal
      (receipts true) one (fun _ _ => true) order [()] [true,false]
    unless total == some true do throwError "Потерян общий остаток"
  Lean.logInfo "Общий остаток неизменен, объём каждого заявления зависит от доказанной очередности"
run_cmd do
  let check := fun early ns view rules =>
    diagnose ["А","Б"] view start ns seen (eventFile policy d true early).journal
      (receipts true) one (fun _ _ => true) rules [()] [true,false]
  let absent := fun (_ : Setoff.Result String) (_ : String) => (.error () : Except Unit Nat)
  let cycle := fun _ : Bool => prior Examples.transfer Examples.transfer
  let unknown := {a with validDeclaration := .pending}
  unless check true [a,b] amount order == some .uniform &&
         check false [a,b] amount order == some .disagreement &&
         check false [a,b] absent order == some .observationError &&
         check true [unknown] absent order == some .postingError &&
         check true [unknown] absent cycle == some .noOrder do
    throwError "Нарушена классификация исходов"
  Lean.logInfo "Все пять исходов и приоритет причин проверены"
run_cmd do
  for early in [true,false] do
    let db := (eventFile policy d true early).journal
    let ws := witnesses amount start [a,b] seen ["А","Б","В"] db (receipts true) one
      (fun _ _ => true) order [()] [true,false]
    let totals := witnesses remaining start [a,b] seen [()] db (receipts true) one
      (fun _ _ => true) order [()] [true,false]
    unless totals.isEmpty && ws.length == (if early then 0 else 4) do
      throwError "Неверное число свидетельств"
    if !early then
      for (i,j) in [("А","Б"),("Б","А")] do
        for c in ["А","Б"] do
          unless ws.contains (i,j,provedIV.effective,⟨1,0⟩,⟨1,0⟩,c) do
            throwError "Пропущено расхождение {i} {j} {c}"
  Lean.logInfo "Все четыре свидетельства по заявлениям найдены, по остатку расхождений нет"
end Cases

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
