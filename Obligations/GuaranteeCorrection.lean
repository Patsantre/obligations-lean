import Obligations.GuaranteePresentation

/-! Пункт 17 Обзора ВС РФ № 1 (2026). Последовательное исправление
замечаний банка к одной позиции своевременно предъявленного требования. -/
namespace Obligations.IndependentGuarantee.Presentation
open Surety (Moment)
variable {Key Party : Type}

structure CorrectionRound (Key Party : Type) where
  version : Filing Key Party
  /-- Установленная доставка бенефициару ответа банка с перечисленными
  конкретными замечаниями к этой редакции. -/
  refusalAt : Moment
  objections : List Key
  addressedByNext : Option Bool

structure Corrections (Key Party : Type) where
  guarantee : Key
  demand : Key
  earlier : List (CorrectionRound Key Party)
  apparentAtFirstReview : List Key
  /-- Установлено ли, что задержку вызвало последовательное предъявление
  замечаний банка, при устранении которых сохранялось то же требование. -/
  delayCausedByBank : Option Bool

def Corrections.versionAt (c : Corrections Key Party) (latest : Filing Key Party) (asOf : Commencement.When) :
    Filing Key Party := Id.run do
  let mut chosen := latest
  for r in c.earlier.reverse do
    if !asOf.covers (.atMoment chosen.main.sent) then chosen := r.version
  return chosen

/-- Дата исходного предъявления сохраняется только в пределах установленной
связи между редакциями. Доставка исправленного комплекта датируется отдельно. -/
def Corrections.filed [DecidableEq Key] [DecidableEq Party] (c : Corrections Key Party)
    (current : Filing Key Party) (policy : Policy Key) (ordinary : Arrival) (asOf : Commencement.When) :
    Except Issue Arrival := do
  let rounds := c.earlier.filter (fun r => r.version.main.sent.before current.main.sent)
  let first :: rest := rounds | return ordinary
  if rest.isEmpty || c.delayCausedByBank = some false then return ordinary
  let mut seen := []
  let mut newObjection := false
  let mut lastRefusal : Option Moment := none
  for r in rounds do
    let v := r.version
    if !current.related v.main || v.subject != current.subject || v.ground != current.ground ||
        v.requested != current.requested then throw .correctionScope
    if lastRefusal.any (fun t => !t.before v.main.sent) then throw .chronology
    if !r.refusalAt.before current.main.sent then throw .chronology
    let .atTime got ← v.requestArrival asOf | throw .correctionScope
    if r.refusalAt.before got then throw .chronology
    if r.objections.isEmpty || r.addressedByNext.isNone then throw .correctionScope
    if r.addressedByNext = some false then return ordinary
    if !seen.isEmpty && r.objections.any (fun k => !seen.contains k && c.apparentAtFirstReview.contains k) then
      newObjection := true
    seen := r.objections ++ seen
    lastRefusal := some r.refusalAt
  if !newObjection then return ordinary
  if c.delayCausedByBank.isNone then throw .correctionScope
  let v := first.version
  if v.form = .oral || v.form = .unidentifiedWriting || !policy.channels.all (·.contains v.main.channel) then
    throw .correctionScope
  -- Если из первого комплекта нельзя установить, о каком случае шла речь,
  -- тождество позиции требует отдельной оценки.
  let causeOnly := {policy with required := []}
  let .ok (.assembled details) := v.inspect causeOnly (.atMoment first.refusalAt) | throw .correctionScope
  let .atTime _ := details.arrived | throw .correctionScope
  v.main.filingTime policy.deadline asOf

end Obligations.IndependentGuarantee.Presentation
