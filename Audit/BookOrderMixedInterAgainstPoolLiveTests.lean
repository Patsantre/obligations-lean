import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSafety
import Audit.BookOrderMixedInterAgainstPoolTests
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
namespace TimedReplay
namespace Against
namespace Pool
namespace Live
open Subsidiary (Portion)
namespace Samples
open Pool.Examples
open Titles.Former.NoticeTests (legal)
set_option maxHeartbeats 16000000

def between (x n y : Nat) : Batch String :=
  let r := Cases412.resale
  let src := {Pool.Examples.original "Н" 1 "поставка" with
    cash := [Cases412.wire 88 "Н" n 4]
    more := [(2,⟨{r with move := {r.move with effective := Cases412.day 5}},none⟩)]}
  {Pool.Examples.successive x y with register := fun _ => src}

def verify (b : Batch String) (es : List Event) (test : Live.Report String → Bool) :=
  (checkBook ⟨b,Cases412.day 6⟩ .sarbash2016 test).run (legal es)

def inspect (b : Batch String) (z : Live.Report String) : Option (Σ n, Cursor String n) := do
  let line ← z.lines.head?
  let s ← atClose (closing ⟨b,Cases412.day 6⟩) z line.plan.a
  return ⟨_,s⟩

def verifyAmounts (b : Batch String) (x n y : Nat) :=
  verify b [] fun z =>
    amounts x y (report z) &&
    match inspect b z with
    | none => false
    | some ⟨_,s⟩ => marked .cash s.stock == n && marked .offset s.stock == x+y &&
      s.state.account.remaining == 1000-x-n-y &&
      s.state.stages.map (·.quantity) == [1000,1000-x-n]

run_cmd do
  let b₁ := paidAfter 0 300
  unless verify b₁ [] (fun z => match inspect b₁ z with
    | none => false
    | some ⟨_,s⟩ => s.state.account.remaining == 600 && marked .offset s.stock == 300 &&
        (s.stock.spent.filter (·.reason == .cash)).map Mark.part == [⟨300,400⟩]) do
    throwError "платёж после зачёта"
  unless verifyAmounts (between 300 100 300) 300 100 200 do throwError "уступка остатка"
  unless verifyAmounts (between 300 600 300) 300 600 100 do throwError "предел остатка"
  for n in [700,701,900,1000,1200] do
    let f := between 300 n 300
    unless verifyAmounts f 300 700 0 && verify f [] (fun z =>
      match inspect f z with
      | none => false
      | some ⟨_,s⟩ => s.state.account.otherUnapplied == n-700) do throwError "переплата {n}"
  let base := between 300 100 300
  let part := {base with register := fun k => {base.register k with scope := {principal := .amount 550}}}
  unless verify part [] (fun z => amounts 300 150 (report z) &&
    match inspect part z with
    | none => false
    | some ⟨_,s⟩ => s.state.account.remaining == 450 && s.state.account.retained == 450 &&
        s.state.stages.map (·.quantity) == [550,150]) do throwError "оставленная доля"
  unless verify (race 300 300) [a,b] (fun z => amounts 300 200 (report z)) do throwError "очередь"
  if verify (Pool.Examples.list [first 300,first 300]) [] (fun _ => true) then throwError "повтор"
open ChargeTests BookSanctionTests
def steady (f : Batch String) (mode : AssignedSetoff.Reading) (view : ReportData String Unit → Option Nat) :=
  Live.robust ⟨f,Cases412.day 6⟩ mode (fun z => view (report z)) (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => constant true) [()] [()]

run_cmd do
  for mode in [AssignedSetoff.Reading.sarbash2016,.plenum54] do
    let f := race 300 300
    unless steady f mode Pool.Examples.combined == some true && steady f mode (outcome "А") == some false &&
        steady (between 300 600 300) mode (outcome "Б") == some true do
      throwError "устойчивость вывода при разных порядках доставки"
end Samples
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
