import Lean.Elab.Command
import Audit.BookOrderMixedInterShared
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
namespace Bridge
open BatchPayments (Debt)

namespace CompareTests
open ChargeTests BookSanctionTests ExamplesPay
open BatchLiabilityTests (seen)
open BatchSettlementTests (start)
set_option maxHeartbeats 8000000
def keys : Keys String :=
  ⟨big.payment.payment.first,big.payment.payment.second,BatchLiabilityTests.first.active.target⟩
def test (ks : Keys String) (ps : Queue String) (x y z : Event) :=
  checkBoth ks [BatchLiabilityTests.first] seen start ps (eventFile policy Cases.d true true).journal
    (receipts true) one (fun _ _ => true) (fun k : Bool => if k then prior x y else prior y z)
    [()] [true,false]

run_cmd do
  for (x,y,z,_) in orders do
    unless test keys [big,little] x y z == some true do
      throwError "Пропущено согласие ведомостей {repr x.2}, {repr y.2}, {repr z.2}"
  let bad := fun k => test k [big] decl (point big) (point little)
  unless bad {keys with primary := keys.second,second := keys.primary} == some false &&
      bad {keys with primary := {keys.primary with duty := "подмена"}} == some false &&
      bad {keys with counter := {keys.counter with debtor := "иной"}} == some false do
    throwError "Подмена ключей"
  let wrong := checkBoth keys [BatchLiabilityTests.first] seen start [big]
    (eventFile policy Cases.d true true).journal (receipts true) one (fun _ _ => true)
    (fun k : Bool => if k then prior (delivery "А" ⟨3,0⟩) (point big)
      else prior (point big) decl) [()] [true,false]
  unless wrong == some false do throwError "Потерян платёж между доставкой и решением"
  Lean.logInfo "Сверены оба расчёта на шести порядках, обнаружена подмена долга и расхождение хронологий"
end CompareTests

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
