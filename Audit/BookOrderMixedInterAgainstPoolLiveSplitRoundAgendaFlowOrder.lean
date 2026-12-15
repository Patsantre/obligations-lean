import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowCalendar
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

def ordered : List (Item P) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => (c (tag x)).before (c (tag y))) && ordered xs

def respects (r : Relation) : List (Item P) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, r (tag x,tag y) = true) ∧ respects r xs

variable (f : File P)
theorem order_exact {r : Relation} (hr : chronological r) :
    ordered (stamp (keys f) r) (sort (stamp (keys f) r) f.actions) = true ↔
      respects r (sort (stamp (keys f) r) f.actions) := by
  let d := stamp (keys f) r
  suffices ∀ xs : List (Item P), (∀ x ∈ xs, tag x ∈ keys f) →
      (ordered d xs = true ↔ respects r xs) by
    apply this
    intro x h
    unfold keys
    exact List.mem_append_of_mem_left _ (List.mem_map_of_mem tag ((member ..).mp h))
  intro xs h
  induction xs with
  | nil => simp [ordered,respects]
  | cons x xs ih =>
    have sub : ∀ y ∈ xs, tag y ∈ keys f := fun y m => h y (.tail _ m)
    have eq (y : Item P) (m : y ∈ xs) :=
      reflects hr (keys f) _ _ (h x (.head _)) (sub y m)
    simp only [ordered,respects,Bool.and_eq_true,List.all_eq_true,ih sub]
    exact and_congr (forall_congr' fun y => forall_congr' fun m => by rw [show d = _ from rfl,eq y m]) Iff.rfl

structure Script (P : Type) where
  target : Target P
  actions : List (Flow.Event P)
  letters : List (Letter P)

def script : Script P :=
  ⟨f.target,(sort c f.actions).map (action f c),f.mail.map (letter f c)⟩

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
