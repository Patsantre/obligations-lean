import Audit.BookOrderMixedInterAgainstPoolStep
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
variable (p : Plan P) (w : State P) (l : Setoff.Result P)

theorem count {A : Type} (p : PlanData P A) (k : Key P) (ms : List Setoff.Match)
    (all : ∀ m ∈ ms, m.declaration = p.a.history.notice.id) (n : Nat) :
    total k (appendLegs p ms) =
      let u := (ms.filter (·.declaration == p.a.history.notice.id)).foldl (fun x m => x+m.units) n - n
      (if active p = k then u else 0) + (if passive p = k then u else 0) := by
  induction ms generalizing n with
  | nil => simp [total,appendLegs]
  | cons m ms ih =>
    rw [List.forall_mem_cons] at all
    simp only [appendLegs,total,List.filter_cons,all.1,beq_self_eq_true,if_true,List.foldl,
      (equalExtinction m).1,(equalExtinction m).2,ih all.2 (n+m.units)]
    have low (xs : List Setoff.Match) (a : Nat) : a ≤ xs.foldl (fun x m => x+m.units) a := by
      induction xs generalizing a with
      | nil => exact Nat.le_refl _
      | cons x xs h => exact Nat.le_trans (Nat.le_add_right ..) (h _)
    have step := low (ms.filter (·.declaration == p.a.history.notice.id)) (n+m.units)
    split <;> split <;> omega

theorem increment (ok : valid p w l) (k : Key P) :
    total k (push p w l).journal = total k w.journal +
      (if active p = k then used p l else 0) + (if passive p = k then used p l else 0) := by
  rw [push,plus,count p k l.entries ok.2.2.1 0]
  simp only [Nat.sub_zero,used,Setoff.Result.applied]
  omega

theorem certified {A : Type} (p : PlanData P A) (w : State P) (l : Setoff.Result P) (run : post p w = .ok l) :
    AssignedSetoff.Lawful (book p w) p.a.history.notice p.a.cut l := by
  cases h : p.params with
  | none =>
    simp [post,h] at run
    subst l
    exact idleLaw _ _ _
  | some params =>
    apply lawful _ _ _ p.a.reading.1 p.a.reading.2 params
    simpa [post,h] using run

theorem pairedAppend {base rows final : Rows P} {xs ys : List Setoff.Match}
    (h : PairedRecords base rows xs) (g : PairedRecords rows final ys) :
    PairedRecords base final (ys ++ xs) := by
  induction g with
  | initial => exact h
  | post _ m a b id t target ih => exact .post ih m a b id t target

theorem paired {base : Rows P} (h : PairedRecords base w.rows w.entries)
    (run : post p w = .ok l) (ok : valid p w l) :
    PairedRecords base (push p w l).rows (push p w l).entries :=
  pairedAppend h (pair _ _ _ _ ok.1 (certified p w l run))

theorem addressed {a : Case P} (prep : prepare a = some p) (ok : valid p w l)
    (pos : 0 < used p l) : a.history.notice.recipient = p.alone.holder := by
  have bound : used p l ≤ p.alone.applied := ok.2.2.2.1
  exact (recipient _ _ (corresponds _ _ prep).2.1 (Nat.lt_of_lt_of_le pos bound)).1
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
