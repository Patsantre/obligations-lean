import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundPost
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
abbrev Letter (P : Type) := ClaimTransfer.Notice String P
abbrev Stage (P : Type) := ClaimTransfer.Stage String P

structure Link (P : Type) where
  parts : Parts
  step : Stage P

structure Receipt (P : Type) where
  id : String
  time : Moment
  holder : P
  recipient : P
  tender : Nat
  credited : Nat
  misdirected : Nat
  excess : Nat

structure Journal (P : Type) where
  page : Page P
  links : List (Link P) := []
  receipts : List (Receipt P) := []

def route (b : Base P) (w : Journal P) (u : Nat) :=
  let prior := if (grant b.cursor).any (·.has u) then b.cursor.state.stages else []
  prior ++ (w.links.reverse.filter (fun l => l.parts.any (·.has u))).map Link.step

def cuts (b : Base P) (w : Journal P) :=
  (grant b.cursor).toList ++ w.links.bind Link.parts

def samples (b : Base P) (w : Journal P) (ps : Parts) :=
  (ps.bind fun p => p.pieces (cuts b w) (fun _ => true)).map Portion.lo

def extend (b : Base P) (letters : List (Letter P)) (path : List (Stage P)) : Base P :=
  let f := b.origin.history.price
  let src := {f.chain.base with notices := f.chain.base.notices ++ letters}
  let history := {b.origin.history with price := {f with chain := {f.chain with base := src}}}
  ⟨{b.origin with history}, {b.cursor with state := {b.cursor.state with stages := path}}⟩

def addSale (b : Base P) (w : Journal P) (x : Sale P) : Option (Journal P) := do
  let r := w.page.record
  let p := x.proposal
  if !r.through.before p.move.effective || r.seen.contains p.id || x.terms.edition != .book2016 then none else
  let c ← trade b.origin.history.price r.sheet x
  let file := localFile b.origin.history.price r.sheet x
  let s ← (file.move (ClaimTransfer.Account.opening file.claim)).toOption
  let ps := (splitAt (owned c.source r.sheet.lots) c.units).1
  let step : Stage P := ⟨p,s.finding,c.units,s.byIdentity⟩
  let page := {w.page with record := next r (.sell x) c}
  return {w with page,links := ⟨ps,step⟩ :: w.links}

theorem sale_safe (b : Base P) (w z : Journal P) (x : Sale P) {n : Nat}
    (h : addSale b w x = some z) (v : sound n w.page.record.sheet) :
    sound n z.page.record.sheet ∧ z.page.core = w.page.core ∧ z.receipts = w.receipts ∧
    ∃ c, trade b.origin.history.price w.page.record.sheet x = some c ∧
      accounting w.page.record.sheet c ∧ z.page.record.sheet = effect w.page.record.sheet c := by
  let f := b.origin.history.price
  let file := localFile f w.page.record.sheet x
  unfold addSale at h
  dsimp only at h
  split at h
  · contradiction
  cases e : trade b.origin.history.price w.page.record.sheet x with
  | none => simp [e] at h
  | some c =>
    cases g : (file.move (ClaimTransfer.Account.opening file.claim)).toOption <;>
      simp [e,show localFile b.origin.history.price w.page.record.sheet x = file from rfl,g] at h
    subst z
    exact ⟨preserves _ _ _ _ v,rfl,rfl,c,rfl,accounts _ _ (trade_precise _ _ _ _ e),rfl⟩
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
