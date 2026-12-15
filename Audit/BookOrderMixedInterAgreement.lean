import Audit.BookOrderMixedInterEncode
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

def tracked (xs : Queue P) (ys : Stages P) :=
  xs.map (fun p => (point p,point p)) ++ ys.map (fun s => (delivery s.notice.id s.decision,event s))

def compares (es : List Edge) : Constraint where
  reads := pairs (es.map Prod.fst) ++ pairs (es.map Prod.snd)
  run := fun r => es.all fun x => es.all fun y => r (x.1,y.1) == r (x.2,y.2)
  stable := by
    intro f g h
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,beq_iff_eq]
    have mem (q : Edge → Event) (x y : Edge) (l : x ∈ es) (k : y ∈ es) :
        (q x,q y) ∈ pairs (es.map q) :=
      (Composition.member_bind ..).mpr ⟨_,List.mem_map_of_mem q l,
        List.mem_map_of_mem (fun z => (q x,z)) (List.mem_map_of_mem q k)⟩
    apply forall_congr'
    intro x
    apply forall_congr'
    intro l
    apply forall_congr'
    intro y
    apply forall_congr'
    intro k
    rw [h _ (List.mem_append_of_mem_left _ (mem Prod.fst x y l k)),
      h _ (List.mem_append_of_mem_right _ (mem Prod.snd x y l k))]

def alignedKeys (xs : Queue P) (ys : Stages P) (r : Relation) :=
  ∀ x ∈ tracked xs ys, ∀ y ∈ tracked xs ys, r (x.1,y.1) = r (x.2,y.2)

theorem compare_exact (xs : Queue P) (ys : Stages P) (r : Relation) :
    (compares (tracked xs ys)).run r = true ↔ alignedKeys xs ys r := by
  simp [compares,List.all_eq_true,alignedKeys]

theorem samePriority {xs : Queue P} {ys : Stages P} {r : Relation}
    (h : alignedKeys xs ys r) {p : Ticket P} (m : p ∈ xs) {s : Stage P} (k : s ∈ ys) :
    r (delivery s.notice.id s.decision,point p) = r (event s,point p) :=
  h _ (List.mem_append_of_mem_right _ (List.mem_map_of_mem
    (fun z => (delivery z.notice.id z.decision,event z)) k)) _
    (List.mem_append_of_mem_left _ (List.mem_map_of_mem (fun z => (point z,point z)) m))

variable (ls : Lines P) (out : Setoff.Result P)

def item (s t : Chain.State) : Chain.Entry → Bool
  | .offset _ doc _ => out.applied doc == t.used - s.used
  | .pay lot _ => ls.any fun z =>
      point z.1 == extra lot.sold 1 lot.id && z.1.payment.payment.cash == lot.proceeds &&
      z.2.1.first == s.debts.first - t.debts.first && z.2.1.second == s.debts.second - t.debts.second &&
      z.2.2 .unapplied == t.unused - s.unused &&
      z.2.2 (.debt .first) == t.debts.first && z.2.2 (.debt .second) == t.debts.second

def verify : Chain.State → List Chain.Entry → Option Chain.State
  | s,[] => some s
  | s,e :: es => match Chain.step s e with
    | .error _ => none
    | .ok t => if item ls out s t e then verify t es else none

inductive Reconciled : Chain.State → List Chain.Entry → Chain.State → Prop
  | nil (s) : Reconciled s [] s
  | cons {s t u e es} (step : Chain.step s e = .ok t) (checked : item ls out s t e = true)
      (rest : Reconciled t es u) : Reconciled s (e :: es) u

theorem verify_exact (s : Chain.State) (es : List Chain.Entry) (u : Chain.State) :
    verify ls out s es = some u ↔ Reconciled ls out s es u := by
  constructor
  · induction es generalizing s with
    | nil =>
      intro h; cases Option.some.inj h
      exact .nil _
    | cons e es ih =>
      cases h : Chain.step s e with
      | error => simp [verify,h]
      | ok t =>
        cases k : item ls out s t e with
        | false => simp [verify,h,k]
        | true =>
          intro pass
          exact .cons h k (ih t (by simpa [verify,h,k] using pass))
  intro h
  induction h with
  | nil => rfl
  | cons step checked _ ih => simp [verify,step,checked,ih]

theorem book_exact {s t : Chain.State} {es : List Chain.Entry} (h : Reconciled ls out s es t) :
    Chain.book s es = .ok t := by
  induction h with
  | nil => rfl
  | cons step _ _ ih => simp [Chain.book,step,Except.bind,ih]

end Bridge
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
