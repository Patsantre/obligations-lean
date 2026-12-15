import Lean.Elab.Command
import Audit.BookOrderMixedInterHolderUniversal
import Audit.BookOrderMixedInterTests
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
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Trial
open ChargeTests BookSanctionTests ExamplesPay
open BatchLiabilityTests (seen)
open BatchSettlementTests (start)
set_option maxHeartbeats 8000000
def sale (lo hi : Nat) (seller buyer : String) (day := 3) : Path.Deed String :=
  .assign "поставка" {id := buyer,move := ⟨"цена","Д",seller,buyer,⟨day,0⟩⟩,route := .agreement true true} {} ⟨lo,hi⟩
def file (ds : List (Path.Deed String)) (n := 1000) : Path.File String :=
  {source := ⟨little.payment.payment.first,n⟩,deeds := ds}
def claim (lo hi n : Nat) (name := "Н") : Claim String := ⟨⟨lo,hi⟩,⟨.sole "Д",name⟩,n⟩
def tag (_ : Path.Deed String) := 77
def move := mark tag (sale 0 1000 "К" "Н")
def test (f : Path.File String) (qs : List (Claim String)) (x y z : Event) :=
  checkBoth [BatchLiabilityTests.first] seen start [little] f tag qs
    (eventFile policy Cases.d true true).journal (receipts true) one (fun _ _ => true)
    (fun k : Bool => if k then prior x y else prior y z) [()] [true,false]
def sure (x y z : Event) :=
  certain [BatchLiabilityTests.first] seen start [little] (file [sale 0 1000 "К" "Н"]) tag
    [claim 0 1000 300] (eventFile policy Cases.d true true).journal (receipts true) one
    (fun _ _ => true) (fun k : Bool => if k then prior x y else prior x z) [()] [true,false]

def p := point little
run_cmd do
  for (x,y,z,paid) in [(move,p,decl,0),(move,decl,p,0),(p,move,decl,400),
      (decl,move,p,300),(p,decl,move,700),(decl,p,move,700)] do
    for lo in [0,299,300,399,400,699,700] do
      let f := file [sale lo 1000 "К" "Н"]
      let got := test f [claim lo 1000 300] x y z
      unless got == some (decide (paid ≤ lo)) do throwError m!"lo={lo}, paid={paid}, got={got}"
  unless sure move p decl && !sure p move decl && !sure p p decl do throwError "order"
  let d := sale 0 1000 "К" "Н"
  let q := claim 0 1000 300
  let next := sale 700 1000 "Н" "В" 4
  unless test (file [next,d]) [claim 700 1000 300 "В"] move p decl == some true do
    throwError "resale"
  for (f,qs) in [(file [d],[]),(file [d] 999,[q]),(file [d],[claim 0 1000 299]),
      (file [d],[q,claim 700 1000 300 "К"]),(file [d],[claim 0 700 0]),
      (file [next],[claim 700 1000 300 "В"]),(file [d,next],[q]),
      (file [d,sale 699 1000 "Н" "В" 4],[claim 699 1000 300 "В"]),
      (file [sale 0 700 "К" "Н",sale 700 1000 "К" "В"],[claim 700 1000 300 "В"])] do
    unless test f qs move p decl == some false do throwError "invalid title accepted"
end Trial
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
