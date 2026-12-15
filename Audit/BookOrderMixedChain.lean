import Audit.BookOrderMixedSetoff
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Chain
inductive Entry where
  | pay (lot : Lot) (allocation : PaymentAllocation.Order)
  | offset (delivered : Moment) (doc : String) (limit : Nat)
  deriving DecidableEq

def key : Entry → Event
  | .pay x _ => extra x.sold 1 x.id
  | .offset t doc _ => extra t 0 (digits doc.data)

def clean (xs : List Entry) :=
  xs.all fun x => xs.all fun y => decide (key x = key y → x = y)

theorem clean_exact (xs : List Entry) :
    clean xs = true ↔ ∀ x ∈ xs, ∀ y ∈ xs, key x = key y → x = y := by
  simp only [clean,List.all_eq_true,decide_eq_true_eq]

variable (r : Relation)
def place (x : Entry) : List Entry → List Entry
  | [] => [x]
  | y :: ys => if x = y then y :: ys else
      if r (key x,key y) then x :: y :: ys else y :: place x ys

def sort : List Entry → List Entry
  | [] => []
  | x :: xs => place r x (sort xs)

def ordered : List Entry → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, r (key x,key y) = true) ∧ ordered xs

theorem member_place (x y : Entry) (xs : List Entry) :
    y ∈ place r x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [place]
  | cons z zs ih =>
    rw [place]
    split
    · rename_i h; subst z; simp
    split
    · simp
    simp only [List.mem_cons,ih]
    exact or_left_comm

theorem member_sort (x : Entry) (xs : List Entry) :
    x ∈ sort r xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sort]
  | cons y ys ih => rw [sort,member_place,ih,List.mem_cons]

theorem place_order (c : chronological r) (x : Entry) (xs : List Entry)
    (fresh : ∀ y ∈ xs, key x = key y → x = y) (ok : ordered r xs) :
    ordered r (place r x xs) := by
  induction xs with
  | nil => simp [place,ordered]
  | cons y ys ih =>
    rw [place]
    split
    · exact ok
    rename_i ne
    rw [ordered] at ok
    split
    · rename_i p
      refine ⟨?_,ok⟩
      intro z m
      rcases List.mem_cons.mp m with rfl|h
      · exact p
      exact c.1.trans _ _ _ p (ok.1 z h)
    rename_i off
    refine ⟨?_,ih (fun z m => fresh z (.tail _ m)) ok.2⟩
    intro z m
    rcases (member_place ..).mp m with rfl|h
    · exact (c.1.total _ _ (fun e => ne (fresh y (.head _) e))).resolve_left off
    exact ok.1 _ h

theorem sorted (c : chronological r) (xs : List Entry) (h : clean xs = true) :
    ordered r (sort r xs) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    have good := (clean_exact _).mp h
    exact place_order r c x _ (fun y m => good x (.head _) y (.tail _ ((member_sort ..).mp m)))
      (ih ((clean_exact _).mpr (fun y n z k => good y (.tail _ n) z (.tail _ k))))
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
