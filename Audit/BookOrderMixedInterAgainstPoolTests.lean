import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolCases
import Audit.BookOrderMixedInterAgainstPoolAll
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
namespace Examples
open ChargeTests BookSanctionTests
open Titles.Former.NoticeTests (legal)
set_option maxHeartbeats 16000000

def checkOrder (f : Batch String) (es : List Event) (test : Report String → Bool) :=
  (Pool.check ⟨f,Cases412.day 6⟩ .sarbash2016 test).run (legal es)

variable {A : Type}
def outcome (name : String) (z : ReportData String A) :=
  (z.lines.find? fun l => l.plan.a.history.notice.id == name).map fun l => used l.plan l.out

def stable (f : Batch String) (view : Report String → Option Nat) :=
  Pool.robust ⟨f,Cases412.day 6⟩ .sarbash2016 view (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun _ : Unit => constant true) [()] [()]

def combined (z : ReportData String A) := some (sum (first 300).notice.active.target z)
def scopedRequest (q : Request String) (lo hi : Nat) : Request String :=
  {q with notice := {q.notice with passive := {q.notice.passive with extent := .part ⟨lo,hi⟩}}}

def overlap (x y : Nat) : Batch String :=
  let f := successive 500 500
  {f with requests := [scopedRequest (issue "Б" "поставка" "В" 6 500) x y,
    scopedRequest (issue "А" "поставка" "Н" 3 500) 0 200]}

def paidAfter (lo hi : Nat) : Batch String :=
  let f := {original "Н" 1 "поставка" with cash := [Cases412.wire 88 "Н" 100 6]}
  ⟨Cases412.book 1,fun _ => f,[scopedRequest (first 300) lo hi]⟩

def amounts (x y : Nat) (z : ReportData String A) :=
  outcome "А" z == some x && outcome "Б" z == some y && combined z == some (x+y)

run_cmd do
  let any := fun _ : Report String => true
  let test := race 300 300
  unless checkOrder test [a,b] (amounts 300 200) && checkOrder test [b,a] (amounts 200 300) do
    throwError "общий активный долг"
  unless stable test (outcome "А") == some false && stable test combined == some true do
    throwError "неопределённость очерёдности"
  unless checkOrder (successive 300 300) [] (amounts 300 200) &&
      checkOrder (successive 500 300) [] (amounts 500 0) do throwError "следующий приобретатель"
  unless checkOrder (overlap 0 200) [] (amounts 200 0) &&
      checkOrder (overlap 100 400) [] (amounts 200 200) &&
      checkOrder (overlap 200 500) [] (amounts 200 300) do throwError "участки"
  let wrong := issue "Б" "подряд" "Н" 5 300
  unless checkOrder (list [first 300,wrong]) [b,a] (amounts 300 0) do throwError "адресат"
  let barred := {(first 300).notice.active with limitationExpired := .decided true (Cases412.day 1)}
  let expired := {first 300 with notice := {(first 300).notice with active := barred}}
  unless checkOrder (list [expired,second 300]) [a,b] (amounts 0 300) do throwError "давность"
  if checkOrder (list [first 300,first 300]) [a,b] any then throwError "повтор номера"
  if checkOrder (paidAfter 0 300) [] any then throwError "повторно списаны те же единицы"
  unless checkOrder (paidAfter 200 500) [] (fun z => outcome "А" z == some 300) do
    throwError "раздельный платёж"
end Examples
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
