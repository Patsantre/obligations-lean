import Lean.Elab.Command
import Audit.BookOrderMixedSetoff
import Audit.BookOrderChronologyTests
import Audit.BookOrderMixedOutcomes
import Audit.BookOrderMixedPair
import Audit.BookOrderMixedResults
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Examples
open ChargeTests BookSanctionTests
set_option maxHeartbeats 6000000

def offset : Offset :=
  ⟨⟨99,provedIV.effective,8⟩,provedIV.effective,"A",⟨5,7⟩,3,3,.firstThen .first⟩
def transfer := original (assignment raw.deal.effective (reference raw))
def receipt := original (cash (followUp true))
def constraints (used : Nat) : Fin 3 → Constraint
  | 0 => prior receipt offset.paid
  | 1 => prior offset.notice transfer
  | _ => offset.observe (fun b => decide (b.applied = used))

variable (delta : Observed) (first : Bool)
def run (used : Nat) (ids : List (Fin 3)) :=
  Mixed.audit (eventFile policy delta true first).journal (receipts true) one
    (fun _ _ => true) (constraints used) [()] ids


theorem exact_result (used : Nat) (f : Policy String) :
    run delta first used [0,1,2] = some true ↔
      Mixed.joint105 (sample delta true first) f one (fun _ _ => true) (constraints used) := by
  apply Mixed.finite105 _ _ _ _ _ (sample_filed delta true first f) _ _
  · intro i; cases i; simp
  intro i
  have cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  simp [cases3]

run_cmd do
  let d : Observed := ⟨17,by decide⟩
  for (first,used,ids,want) in
      [(false,0,[0,1,2],false),(false,0,[0,1],true),(false,0,[0,2],true),
       (false,0,[1,2],true),(false,3,[0,1,2],true),(true,0,[0,1,2],true)] do
    unless run d first used ids == some want do throwError "Ошибка очередности {first}, {used}, {ids}"
  Lean.logInfo "Общий порядок проверен для шести вариантов уступки, поступления, платежа и зачёта"

def possibleBalances (delta : Observed) (first : Bool) :=
  outcomes (eventFile policy delta true first).journal (receipts true) one (fun _ _ => true)
    (fun before : Bool => constraints 0 (if before then 0 else 1)) [()] [false,true] offset

run_cmd do
  let d : Observed := ⟨17,by decide⟩
  let some [.ok only] := possibleBalances d false | throwError "Ожидался один результат"
  let some [.ok before,.ok after] := possibleBalances d true | throwError "Ожидались два результата"
  unless only == after && after == ⟨0,1,0,3,0⟩ && before == ⟨0,4,3,0,0⟩ do
    throwError "Ошибочный остаток или размер зачёта"
  Lean.logInfo "При проводке 300 зачёт равен 3, при проводке 1200 возможны 0 и 3"

open Chain
def ledger (delta : Observed) (first : Bool) (xs : List Chain.Entry) (used : Nat) :=
  Mixed.audit (eventFile policy delta true first).journal (receipts true) one (fun _ _ => true)
    (withBook xs (Chain.initial offset) (fun s => decide (s.used = used))
      (fun before : Bool => constraints 0 (if before then 0 else 1))) [()] [none,some false,some true]

run_cmd do
  let d : Observed := ⟨17,by decide⟩
  let p := payment offset
  let z := declaration offset
  let conflict := payment {offset with payment := {offset.payment with proceeds := 9}}
  for first in [false,true] do
    for used in [0,1,2,3,4] do
      let want := run d first used [0,1,2]
      for xs in [[p,z],[z,p,z],[p,p,z,z]] do
        unless ledger d first xs used == want do throwError "Расхождение с расчётом пары"
      unless ledger d first [p,z,conflict] used == some false do throwError "Подмена суммы"
  let p2 := payment {offset with payment := ⟨100,⟨12,0⟩,4⟩}
  let z2 := declaration {offset with document := "B",delivered := ⟨13,0⟩}
  let xs := [z2,p,z,p2,p]
  unless ledger d false xs 3 == some true && ledger d false xs 0 == some false do
    throwError "Повторные операции"
  Lean.logInfo "Книга платежей и зачётов проверена с копиями, подменой суммы и поздними операциями"

def readings (delta : Observed) (xs : List Chain.Entry) :=
  results (eventFile policy delta true false).journal (receipts true) one (fun _ _ => true)
    (fun _ : Unit => prior receipt offset.paid) [()] [()]
    (readBook xs ⟨⟨1,1⟩,1,0,0⟩)

run_cmd do
  let d : Observed := ⟨17,by decide⟩
  let p := Chain.Entry.pay {offset.payment with proceeds := 1} .proportional
  let z := declaration offset
  let some ys := readings d [z,p] | throwError "Не прочитан журнал"
  unless ys.contains (.unresolved .fractionalUnit) && ys.contains (.settled ⟨⟨0,0⟩,0,1,0⟩)
      && ys.length == 2 do throwError "Потерян исход при дробном распределении"
  let some bad := readings d [z,p,payment offset] | throwError "Не прочитан журнал"
  unless bad.contains .conflictingEntries && bad.all (· == .conflictingEntries) do
    throwError "Разные суммы платежа приняты за пробел в расчёте"
  Lean.logInfo "Различены несовпадающие копии, дробная доля и полное погашение"
end Examples

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
