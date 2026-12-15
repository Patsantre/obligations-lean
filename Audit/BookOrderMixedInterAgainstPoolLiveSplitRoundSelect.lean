import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundPayment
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
def options (b : Base P) (w : Journal P) (letters : List (Letter P)) (q : Request P) :
    Option (List (Base P)) := do
  let g ← grant b.cursor
  let t ← q.notice.delivered
  let d := duty (statement b q t) w.page.record.sheet
  let ask ← (d.range q.notice.passive.extent).toOption
  let region := AssignedSetoff.intersect g ask
  let ps := (owned q.notice.recipient w.page.record.sheet.lots).map (AssignedSetoff.intersect region)
  let us := samples b w ps
  if us.isEmpty then return [extend b letters b.cursor.state.stages]
  return us.map (fun u => extend b letters (route b w u))

def select (b : Base P) (w : Journal P) (letters : List (Letter P)) (q : Request P) :
    Option (Journal P) := do
  let somePlans ← options b w letters q
  let a :: rest := somePlans | none
  let y ← postOne a w.page q
  if rest.all (fun c => ((postOne c w.page q).map (·.core.entries)) == some y.core.entries) then
    some {w with page := y}
  else none

theorem selected (b : Base P) (w z : Journal P) (letters : List (Letter P)) (q : Request P)
    (h : select b w letters q = some z) :
    ∃ a rest, options b w letters q = some (a :: rest) ∧ posted a w.page q z.page ∧
      z.receipts = w.receipts ∧
      ∀ c ∈ rest, ∃ y, posted c w.page q y ∧ y.core.entries = z.page.core.entries := by
  cases e : options b w letters q with
  | none => simp [select,e] at h
  | some opts =>
    cases opts with
    | nil => simp [select,e] at h
    | cons a rest =>
      cases g : postOne a w.page q with
      | none => simp [select,e,g] at h
      | some y =>
        simp [select,e,g,List.all_eq_true] at h
        obtain ⟨all,rfl⟩ := h
        refine ⟨a,rest,rfl,(post_exact ..).mp g,rfl,?_⟩
        intro c m
        have ih := all c m
        cases u : postOne c w.page q with
        | none => simp [u] at ih
        | some v => exact ⟨v,(post_exact ..).mp u,by simpa [u] using ih⟩
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
