import Lean.Elab.Command
import Audit.BookOrderMixedInterHolderFormerCases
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
namespace Former
namespace NoticeTests
open ExamplesPay
set_option maxHeartbeats 30000000
run_cmd do
  let early := [effect,arrive,paid,decl]
  let later := [effect,paid,arrive,decl]
  let advance := [arrive,effect,paid,decl]
  let wrong := outcome 800 300 700
  let ok := outcome 0 200 0
  let any := fun _ : Record String => true
  unless scenario sale effect arrive paid wrong && scenario sale arrive effect paid ok &&
      scenario sale effect paid arrive ok do throwError "общая хронология"
  unless incomplete sale any && !incomplete sale ok && !incomplete sale wrong do
    throwError "порядок не установлен"
  unless trial (withMail {mail with clearFutureDate := true}) [big] advance wrong do
    throwError "определённый будущий переход"
  for n in [{mail with delivery := .notDelivered},{mail with addressedTo := "Х"},
      {mail with identifiesScope := false},{mail with right := "чужое"},{mail with sender := "Х"}] do
    unless trial (withMail n) [big] early ok do throwError "ненадлежащее уведомление"
  let unproved := {mail with delivery := .unproved}
  let doubt := withMail unproved
  for d in [doubt,{sale with letters := [(9,mail),(9,mail)]},
      {sale with letters := [(9,{mail with delivery := .received ⟨1,0⟩})]}] do
    if trial d [big] early any then throwError "ошибка доказательств"
  unless trial {sale with letters := [(9,mail),(10,unproved)]} [big] early wrong do
    throwError "независимое подтверждение"
  let fromBuyer := {mail with sender := "Н",mayPayOldAgain := some day}
  let again := returnDate 9 day
  let confirmed := confirmation 9 day
  let d := withMail {fromBuyer with confirmed := some day}
  unless trial d [big] [effect,arrive,again,paid,confirmed,decl] ok &&
      trial d [big] [effect,arrive,again,confirmed,paid,decl] wrong do throwError "подтверждение"
  let docs := {withMail fromBuyer with proofs := [paper]}
  unless trial docs [big] [effect,arrive,again,paid,proofKey paper,decl] ok &&
      trial docs [big] [effect,arrive,again,proofKey paper,paid,decl] wrong do throwError "доказательство"
  unless trial sale [big,little] [effect,point little,arrive,paid,decl] (outcome 800 300 300) do
    throwError "две квитанции"
  if trial sale [big,big] early any || trial sale [big] [paid,effect,arrive,decl] any then
    throwError "повторная квитанция или уступка погашенной части"
  unless trial {sale with part := ⟨800,1000⟩} [big] [paid,effect,arrive,decl] ok do
    throwError "передача остатка"
  if trial {sale with part := ⟨500,1000⟩} [big] later any then throwError "чужой участок"

end NoticeTests
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
