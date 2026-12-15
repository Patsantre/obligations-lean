import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundCheck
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
def append (w : Page P) (p : Live.Plan P) (l : Setoff.Result P) (y : Sheet P) : Page P :=
  let r := {w.record with sheet := y,through := p.a.cut,seen := p.a.history.notice.id :: w.record.seen}
  ⟨r,Pool.push p w.core l,⟨p,l⟩ :: w.lines⟩

variable (b : Base P) (w : Page P) (q : Request P)
def postOne : Option (Page P) := do
  let p ← prepare b w q
  let l ← (post p w.core).toOption
  let y ← applyAll p.a.history.notice.recipient p.a.cut w.record.sheet l.entries
  if checkBalances p w.core w.record.sheet l && guardKey p.a (Pool.push p w.core l).journal &&
      (Setoff.evaluate (sourceBook (book p w.core) [p.a.history.notice.id]) [] p.a.cut).toOption.isSome
    then some (append w p l y) else none

def posted (z : Page P) :=
  ∃ p l y, prepare b w q = some p ∧ post p w.core = .ok l ∧
    applyAll p.a.history.notice.recipient p.a.cut w.record.sheet l.entries = some y ∧
    admissible p w.core w.record.sheet l ∧ guardKey p.a (Pool.push p w.core l).journal = true ∧
    (Setoff.evaluate (sourceBook (book p w.core) [p.a.history.notice.id]) [] p.a.cut).toOption.isSome = true ∧
    append w p l y = z

theorem post_exact (z : Page P) : postOne b w q = some z ↔ posted b w q z := by
  cases h : prepare b w q with
  | none => simp [postOne,posted,h]
  | some p =>
    cases e : post p w.core with
    | error => simp [postOne,posted,h,e,Except.toOption]
    | ok l =>
      cases g : applyAll p.a.history.notice.recipient p.a.cut w.record.sheet l.entries <;>
        simp [postOne,posted,h,e,g,Except.toOption,balances_exact,and_assoc]

theorem posted_safe (z : Page P) (ok : posted b w q z) {n : Nat} (v : sound n w.record.sheet)
    {rows : Rows P} (t : PairedRecords rows w.core.rows w.core.entries) :
    sound n z.record.sheet ∧ PairedRecords rows z.core.rows z.core.entries ∧
    ∃ p l, prepare b w q = some p ∧ post p w.core = .ok l ∧
      loss p.a.history.notice.recipient w.record.sheet z.record.sheet (used p l) ∧
      admissible p w.core w.record.sheet l ∧ z.lines = ⟨p,l⟩ :: w.lines := by
  obtain ⟨p,l,y,step,e,g,adm,_,_,rfl⟩ := ok
  have x := exactAmount _ _ p l _ _ v g adm.2.2.1
  exact ⟨x.1,pairedAppend t (pair _ _ _ _ adm.1 (Pool.certified _ _ _ e)),p,l,step,e,x.2,adm,rfl⟩
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
