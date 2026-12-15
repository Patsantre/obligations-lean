import Audit.BookOrderMixedStageKeys
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def targets (xs : Stages P) := xs.map fun x => (event x,event x)
def contains (xs : Stages P) (e : Event) := ∃ x ∈ xs, event x = e

theorem has (xs : Stages P) (e : Event) : incoming (targets xs) e = true ↔ contains xs e := by
  simp only [incoming,targets,List.any_eq_true,List.mem_map,decide_eq_true_eq,contains]
  constructor
  · rintro ⟨_,⟨x,m,rfl⟩,eq⟩
    exact ⟨x,m,eq⟩
  rintro ⟨x,m,h⟩
  exact ⟨_,⟨x,m,rfl⟩,h⟩

theorem miss {xs : Stages P} {e : Event} (ne : ∀ s ∈ xs, event s ≠ e) :
    incoming (targets xs) e = false := by
  cases h : incoming (targets xs) e with
  | false => rfl
  | true =>
    obtain ⟨s,m,k⟩ := (has ..).mp h
    exact (ne s m k).elim

variable (f : Relation)
def rank : Stages P → Relation
  | [] => f
  | _ :: xs => prioritize (targets xs) (rank xs)
def full (xs : Stages P) := prioritize (targets xs) (rank f xs)

theorem linearRank (lin : Linear f) (xs : Stages P) : Linear (rank f xs) := by
  induction xs with
  | nil => exact lin
  | cons _ xs ih => exact priority_linear _ _ ih

def strictly (g : Relation) : Stages P → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, g (event x,event y) = true) ∧ strictly g xs

theorem transport {g h : Relation} {xs : Stages P} (ok : strictly g xs)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, h (event x,event y) = g (event x,event y)) :
    strictly h xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨fun y m => (same x (.head _) y (.tail _ m)).trans (ok.1 y m),
      ih ok.2 (fun u a v b => same u (.tail _ a) v (.tail _ b))⟩

theorem pushed {g : Relation} {xs : Stages P} (ok : strictly g xs) :
    strictly (prioritize (targets xs) g) xs := by
  have yes (s) (m : s ∈ xs) := (has xs (event s)).mpr ⟨s,m,rfl⟩
  apply transport ok
  intro x a y b
  simp only [prioritize,yes x a,yes y b,if_true]

theorem rank_ok (xs : Stages P) (ok : fresh xs) : strictly (rank f xs) xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨?_,pushed (ih ok.2)⟩
    intro y m
    have inY := (has xs (event y)).mpr ⟨y,m,rfl⟩
    simp [rank,prioritize,miss ok.1,inY]

theorem rank_old (xs : Stages P) (x y : Event) :
    rank f xs (original x,original y) = f (original x,original y) := by
  have no (zs : Stages P) (e : Event) : incoming (targets zs) (original e) = false :=
    miss (fun _ _ => Ne.symm (separateKinds _ _ _ _))
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [rank,prioritize,no,if_true,ih]

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
