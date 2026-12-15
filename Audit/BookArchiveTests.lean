import Audit.BookArchiveDiagnosis
import Audit.BookIntakeExample
import Audit.BookNoticeTests
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Tests
open ChargeTests BookSanctionTests
def request (t : BookSanctions.Terms String String) (delta : Option Int) : Common.Request String Nat :=
  let z := Intake.Examples.sample t none delta 1200 8
  ⟨debtOf z.p,z.p.suretyPayment.day,courtId z.q,bankId (Events.raw z.bank),
    z.bank.candidate,z.bank.award,z.terms,z.other,z.contract,z.cut,z.day,z.wish,z.comparison,
    z.actor,z.facts,z.closed,z.hearing,z.cash,z.onDay,z.transfer,z.deal,z.difference,
    z.price,z.side,z.damage,z.path,z.attempt,z.second,z.group,z.job,z.exchange,
    (Intake.Desk.input (Intake.strip z) 0).till,z.fin⟩


def db := eventFile pending ⟨17,by decide⟩ true true
def ask (n : Nat) := {request pending (some 17) with wish := some n}

run_cmd do
  let some _ := load db (ask 12) sarbash | throwError "Исходное дело отклонено"
  let good := fun n m => batch db (fun i : Bool => if i then ask n else ask m) sarbash [false,true]
  unless good 12 12 && good 39 39 && !(good 12 39) do throwError "Выбор по одному делу"
  let [s] := db.journal.sales | throwError "Отчёт"
  let changed := {s with split := {s.split with surplus := s.split.surplus + 1}}
  let replace := fun xs => {db with journal := {db.journal with sales := xs}}
  for ar in [replace [],replace [s,s],replace [changed],{db with banks := []},
      {db with courts := db.courts ++ db.courts},{db with amounts := []}] do
    unless (load ar (ask 12) sarbash).isNone do throwError "Утрата или подмена записи"
  Lean.logInfo "Проверены загрузка исходного дела, согласие и конфликт выбора, шесть изменений архива"

theorem invisibleSurplus (s : Events.Sale String) (out : Surety.PostedPayments String String) :
    let alt := {s.split with surplus := s.split.surplus + 1}
    receive out s.sold.day alt = receive out s.sold.day s.split ∧ alt ≠ s.split := by
  refine ⟨rfl,?_⟩
  intro e
  have bad : s.split.surplus + 1 = s.split.surplus := congrArg Surety.Distribution.surplus e
  omega


run_cmd do
  let req := fun i : Bool => if i then ask 12 else ask 39
  let bad := conflicts db req sarbash (fun _ => true) [false,true]
  unless bad == [(false,true),(true,false)] do throwError "Неверные пары конфликтов"
  for order in [[true,false],[false,true],[false,true,false]] do
    for side in [true,false] do
      let lock := fun i => i == side
      unless validate db req sarbash lock order do throwError "Ошибка сохранения выбора"
      let x := select db req sarbash lock order (ask 12).court
      unless x == some (if side then 12 else 39) do throwError "Выбрано другое решение"
  let invalid := fun i : Bool => if i then ask 12 else {ask 39 with difference := some 18}
  let lost := report db invalid sarbash (fun _ => true) [false,true]
  unless lost == [.unloaded false] do throwError "Ошибка загрузки смешана с расхождением"
  let both := report db req sarbash (fun _ => true) [false,true]
  unless both == [.disagreement false true,.disagreement true false] do
    throwError "Потерян конфликт между двумя допустимыми делами"
  unless (report db req sarbash id [false,true]).isEmpty do throwError "Ложное расхождение"
  Lean.logInfo "Проверены обе конфликтующие пары, перестановки и повтор дела"
end Tests
end Obligations.Audit.BookFill.ArchiveIntake
