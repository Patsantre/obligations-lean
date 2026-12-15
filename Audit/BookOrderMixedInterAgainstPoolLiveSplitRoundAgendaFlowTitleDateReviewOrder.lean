import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDateReviewBasis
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
namespace Review
abbrev Item (P : Type) := Nat × Funds.Transfer P

def tag (i : Item P) := extra i.2.time 43 i.1
def originTag (p : Posting P) := Flow.tag (p.number,.send p.request)
def keys (f : CaseFile P) (xs : List (Item P)) := Dated.keys f ++ xs.map tag

variable (c : Clock)
def insert (x : Item P) : List (Item P) → List (Item P)
  | [] => [x]
  | y :: ys => if (c (tag x)).before (c (tag y)) then x :: y :: ys else y :: insert x ys

def sort : List (Item P) → List (Item P)
  | [] => []
  | x :: xs => insert c x (sort xs)

theorem weight (m : Item P → Nat) (xs : List (Item P)) :
    BatchPayments.sum m (sort c xs) = BatchPayments.sum m xs := by
  have ins (x : Item P) (ys : List (Item P)) :
      BatchPayments.sum m (insert c x ys) = m x + BatchPayments.sum m ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [insert]; split <;> simp only [BatchPayments.sum,ih] <;> omega
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sort,ins,ih]; rfl

theorem member (x : Item P) (xs : List (Item P)) : x ∈ sort c xs ↔ x ∈ xs := by
  have ins (y : Item P) (ys : List (Item P)) : x ∈ insert c y ys ↔ x = y ∨ x ∈ ys := by
    induction ys with
    | nil => simp [insert]
    | cons z zs ih =>
      rw [insert]; split <;> simp only [List.mem_cons,ih,or_left_comm]
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [sort,ins,ih,List.mem_cons]


structure Account (P : Type) where
  debts : List (Due P)
  sent : List (Funds.Transfer P) := []
  last : Option Moment := none

def fresh (u : Report P) (w : Account P) (i : Item P) :=
  let x := i.2
  x.id != "" && x.units > 0 && !(u.register.core.book.page.record.seen.contains x.id) &&
    !(u.journal.posted.any (fun p => p.request.id == x.id)) &&
    !(w.sent.any (fun y => y.id == x.id)) &&
    !(w.last.any (fun t => !(t.before (c (tag i))))) &&
    u.journal.posted.all (fun p => p.request.id != x.source || (c (originTag p)).before (c (tag i)))

def step (u : Report P) (w : Account P) (i : Item P) : Option (Account P) :=
  if fresh c u w i then
    (deduct i.2 w.debts).map fun ds => ⟨ds,i.2 :: w.sent,some (c (tag i))⟩
  else none

def run (u : Report P) : Account P → List (Item P) → Except Issue (Account P)
  | w,[] => .ok w
  | w,i :: xs => match step c u w i with
    | none => .error (.remittance i.2.id)
    | some z => run u z xs

theorem step_exact (u : Report P) (w z : Account P) (i : Item P) (h : step c u w i = some z) :
    fresh c u w i = true ∧ deduct i.2 w.debts = some z.debts ∧
    z.sent = i.2 :: w.sent ∧ z.last = some (c (tag i)) := by
  unfold step at h
  split at h
  · rename_i ok
    cases t : deduct i.2 w.debts <;> simp [t] at h
    subst z
    exact ⟨ok,rfl,rfl,rfl⟩
  contradiction
end Review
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
