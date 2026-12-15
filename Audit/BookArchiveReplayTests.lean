import Audit.BookArchiveComplete
import Audit.BookArchiveTests
import Audit.BookOrderFormCommonUnionCalendarCourtSchedule
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

namespace ReplayTests
open Common.Union.Calendar Common.Union.Calendar.Court
open BookPaymentLiabilityTests BookPayments BookSanctionTests
set_option maxHeartbeats 4500000

def forms (cash day wish : Nat) (delta : Option Int) (i : Bool) :=
  Desk.input (strip (Examples.sample pending (some (if i then wish else 12))
    (if i then delta else some 17) (if i then cash else 1200) (if i then day else 8))) 0

def calendar (cash day wish : Nat) (delta : Option Int) (i : Bool) :
    Family.Tables (forms cash day wish delta i) :=
  ⟨constant _,constant _,constant _,(fromPayments c h start b rs key "просрочка" d sarbash pending
    ⟨constant _,Court.empty,constant _,Court.empty,constant _⟩ (constant _)).data⟩

def run (cash day wish : Nat) (delta : Option Int) (lock : Bool) :=
  Family.reconstruct (forms cash day wish delta) (calendar cash day wish delta) [false,true]
    (by intro i; cases i <;> simp) (fun i => !i || lock)

run_cmd do
  for (cash,day,wish,delta,lock,expect) in
      [(1200,8,12,some 17,true,true),(1200,8,39,some 17,true,false),
       (1200,8,39,some 17,false,true),(1200,8,12,some 18,true,false),
       (1200,8,12,none,true,true),(300,8,12,some 17,false,false),
       (300,9,12,some 17,false,true),(300,6,12,some 17,false,false)] do
    let got := run cash day wish delta lock
    unless got.isSome == expect do
      throwError "Неожиданный ответ для {cash}, {day}, {wish}, {delta}, {lock}"
    if let some (a,rs,f) := got then
      unless a.journal.payments.length == 1 && a.banks.length == 1 && a.courts.length == 1 do
        throwError "Повтор исходной записи"
      for i in [false,true] do
        let some p := ArchiveIntake.load a (rs i) sarbash | throwError "Повторное чтение"
        unless p.cash == (if i then cash else 1200) && f (courtId p.q) == some 12 do
          throwError "Изменение данных"
  Lean.logInfo "Восемь проверок восстановления и повторное чтение всех принятых дел"
end ReplayTests
end Obligations.Audit.BookFill.ArchiveIntake
