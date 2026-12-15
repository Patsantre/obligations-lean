import Audit.BookOrderMixedInterPost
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

abbrev Queue (P : Type) := List (Ticket P)
def options (xs : Queue P) := select (fun _ _ => true) xs

inductive Remove : Queue P → Ticket P → Queue P → Prop
  | head (x xs) : Remove (x :: xs) x xs
  | tail {x y xs ys} : Remove xs x ys → Remove (y :: xs) x (y :: ys)

theorem options_exact (xs : Queue P) (x : Ticket P) (ys : Queue P) :
    (x,ys) ∈ options xs ↔ Remove xs x ys := by
  induction xs generalizing ys with
  | nil => constructor <;> intro h <;> cases h
  | cons y zs ih =>
    constructor
    · intro k
      rcases List.mem_cons.mp k with e|m
      · cases e; exact .head _ _
      obtain ⟨⟨a,b⟩,h,eq⟩ := List.mem_map.mp m
      cases eq
      exact .tail ((ih _).mp (List.mem_filter.mp h).1)
    intro k
    cases k with
    | head => exact .head _
    | tail h => exact .tail _ (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨(ih _).mpr h,rfl⟩,rfl⟩)

theorem removed {xs ys : Queue P} {x : Ticket P} (d : Remove xs x ys) (y : Ticket P) :
    y ∈ xs ↔ y = x ∨ y ∈ ys := by
  induction d with
  | head => simp
  | tail _ ih => simp only [List.mem_cons,ih,or_left_comm]

def next (seen : Moment) (r : Relation) (x : Ticket P) (ys : Queue P) :=
  seen.before x.payment.stamp = false ∧ ∀ y ∈ ys, r (point x,point y) = true

theorem next_unique {seen : Moment} {r : Relation} (hr : chronological r)
    {xs ys zs : Queue P} {x y : Ticket P} (l : Remove xs x ys) (k : Remove xs y zs)
    (a : next seen r x ys) (c : next seen r y zs) : x = y ∧ ys = zs := by
  have eq : x = y := by
    apply Classical.byContradiction
    intro ne
    have m := ((removed l y).mp ((removed k y).mpr (.inl rfl))).resolve_left (Ne.symm ne)
    have n := ((removed k x).mp ((removed l x).mpr (.inl rfl))).resolve_left ne
    exact Bool.false_ne_true ((reverse hr.1 _ _ (a.2 y m)).symm.trans (c.2 x n))
  subst y
  refine ⟨rfl,?_⟩
  induction l generalizing zs with
  | head x xs =>
    cases k with
    | head => rfl
    | tail => exact (Bool.false_ne_true ((hr.1.irrefl _).symm.trans (c.2 _ (.head _)))).elim
  | @tail x y xs ys _ ih =>
    cases k with
    | head => exact (Bool.false_ne_true ((hr.1.irrefl _).symm.trans (a.2 _ (.head _)))).elim
    | tail k =>
      exact congrArg (List.cons y) (ih ⟨a.1,fun _ m => a.2 _ (.tail _ m)⟩ k
        ⟨c.1,fun _ m => c.2 _ (.tail _ m)⟩)

def leads (x : Ticket P) (ys : Queue P) : Constraint where
  reads := ys.map fun y => (point x,point y)
  run := fun r => ys.all fun y => r (point x,point y)
  stable := by
    intro g h eq
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro y
    apply forall_congr'
    intro m
    rw [eq _ (List.mem_map_of_mem (fun z => (point x,point z)) m)]

def viable (seen : Moment) (x : Ticket P) (ys : Queue P) :=
  !seen.before x.payment.stamp && ys.all fun y => !y.payment.stamp.before x.payment.stamp &&
    decide (point y ≠ point x)

theorem next_exact {r : Relation} (hr : chronological r) (seen : Moment) (x : Ticket P) (ys : Queue P) :
    viable seen x ys = true ∧ (leads x ys).run r = true ↔ next seen r x ys := by
  simp only [viable,leads,next,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,decide_eq_true_eq]
  refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  intro y m
  have q := h.2 y m
  constructor
  · cases e : y.payment.stamp.before x.payment.stamp with
    | false => rfl
    | true => exact (Bool.false_ne_true ((reverse hr.1 _ _ q).symm.trans (hr.2 (point y,point x) e))).elim
  intro eq
  rw [eq,hr.1.irrefl] at q
  contradiction

end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
