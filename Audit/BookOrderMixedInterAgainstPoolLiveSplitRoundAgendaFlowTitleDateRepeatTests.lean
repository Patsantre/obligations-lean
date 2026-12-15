import Lean.Elab.Command
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateCash
import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateTests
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
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
namespace Tests
open Cases412 (day)
open Funds.Checks (bill)
set_option maxHeartbeats 32000000

def repeated (n : Nat) (m : Dated.Letter String) :=
  let f := exampleFile 100 "Д" [m]
  {f with
    base.actions := f.base.actions ++ [(4,Flow.Event.send (bill .refund "Д" n 3))]
    orders := f.orders ++ [Order.mk "возврат/3" "А" (some "I") .all]}

run_cmd do
  let early := letter first 12
  let late := letter first 15
  let any := fun _ : Dated.Report String => true
  unless check (repeated 150 early) [] (fun u =>
      amountAt u.journal key == 50 && volume (cashAt u.journal key) == 250 &&
      postedAt u.journal key mistaken == 100 && due (owedAt u.journal key) == 0 &&
      (cashAt u.journal key).map Funds.Transfer.recipient == ["А","Д"]) do
    throwError "повторное исполнение после ошибочной выплаты"
  if check (repeated 150 late) [] any then throwError "повторное погашение защищённой выплаты"
  unless check (repeated 50 late) [] (fun u =>
      amountAt u.journal key == 50 && volume (cashAt u.journal key) == 150 &&
      due (owedAt u.journal key) == 100 && postedAt u.journal key mistaken == 0) do
    throwError "защищённая выплата и доплата"
  let unconfirmed := {early with notice.sender := "А"}
  let elapsed := {unconfirmed with notice.mayPayOldAgain := some (day 12)}
  let confirmed := {elapsed with notice.confirmed := some (day 12)}
  for m in [unconfirmed,confirmed] do
    unless check (exampleFile 100 "Д" [m]) [] (result 0 0) do throwError "запрос доказательства"
  unless check (exampleFile 100 "Д" [elapsed]) [] (result 100 100) do
    throwError "восстановление возможности уплаты"
  let f := exampleFile 100 "Д" []
  let shifted := {first with time := day 13}
  let stampSale := Dated.tag (.sale shifted)
  let g := {f with sales := [shifted]}
  if check g [payment,stampSale] any then throwError "выплата из ещё не возникшей доли"
  unless check g [stampSale,payment] (result 100 100) do throwError "уступка в день уплаты"
  let dup := repeated 50 early
  if check {dup with orders := f.orders ++ f.orders} [] any ||
      check {dup with orders := [⟨"нет","А",none,.all⟩]} [] any ||
      check {dup with letters := [early,early]} [] any ||
      check {dup with sales := [first,first]} [] any then throwError "подмена номера"
end Tests
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
