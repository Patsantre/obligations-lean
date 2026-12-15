import Audit.BookOrderMixedInterAgainstPoolRun
import Audit.BookOrderMixedInterAgainstCases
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
open Cases412 (day sample statement resale)
open Titles.Former.NoticeTests (legal)
def issue (id contract who : String) (day cap : Nat) : Request String :=
  let n := statement 1 who
  let k := {n.passive.target with contract}
  ⟨{n with id,delivery := .received day,limit := some cap,passive := {n.passive with target := k}},
   (Cases412.sample 1 []).basis,.unresolved⟩

def first (n := 300) := issue "А" "поставка" "Н" 5 n
def second (n := 300) := issue "Б" "подряд" "В" 5 n
def original (buyer : String) (id : Nat) (contract : String) : File String :=
  let f := Cases412.sample 1 []
  let p := f.first.2
  {f with contract,letters := [],first := (id,{p with move := {p.move with toParty := buyer,effective := day 2}})}
def list (qs : List (Request String)) : Batch String :=
  ⟨Cases412.book 1,fun k => if k.contract = "поставка" then original "Н" 1 k.contract
    else original "В" 2 k.contract,qs⟩
def race (x y : Nat) := list [second y,first x]
def successive (x y : Nat) : Batch String :=
  let f := {original "Н" 1 "поставка" with more := [(2,⟨resale,none⟩)]}
  ⟨Cases412.book 1,fun _ => f,[issue "Б" "поставка" "В" 6 y,issue "А" "поставка" "Н" 3 x]⟩

def a := delivery "А" (day 5)
def b := delivery "Б" (day 5)
def summarize (z : Report String) :=
  z.lines.map fun line =>
    (line.plan.a.history.notice.id,line.plan.alone.holder,line.plan.alone.applied,used line.plan line.out)
def probe (d : Batch String) (order : List Event) :=
  (execute d .sarbash2016 (stamp (events d) (legal order))).map summarize
end Examples
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
