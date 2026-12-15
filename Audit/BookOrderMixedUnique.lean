import Audit.BookOrderMixedChain
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace Chain
variable (r : Relation)
theorem once (c : chronological r) {x : Entry} {xs : List Entry} (h : ordered r (x :: xs)) :
    x ∉ xs := by
  intro m
  have bad := h.1 x m
  rw [c.1.irrefl] at bad
  contradiction

theorem unique (c : chronological r) (xs ys : List Entry)
    (a : ordered r xs) (b : ordered r ys) (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases ((same y).mpr (.head _))
  | cons x xs ih =>
    cases ys with
    | nil => cases ((same x).mp (.head _))
    | cons y ys =>
      have eq : x = y := by
        apply Classical.byContradiction
        intro ne
        have u := a.1 y ((List.mem_cons.mp ((same y).mpr (.head _))).resolve_left (Ne.symm ne))
        have v := b.1 x ((List.mem_cons.mp ((same x).mp (.head _))).resolve_left ne)
        rw [reverse c.1 _ _ u] at v
        contradiction
      subst y
      apply congrArg (List.cons x)
      apply ih ys a.2 b.2
      intro z
      by_cases e : z = x
      · subst z
        exact iff_of_false (once r c a) (once r c b)
      simpa only [List.mem_cons,e,false_or] using same z

theorem invariant (c : chronological r) (xs ys : List Entry)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) (ok : clean xs = true) :
    clean ys = true ∧ sort r xs = sort r ys := by
  have good := (clean_exact ys).mpr (fun x m y n => (clean_exact xs).mp ok x
    ((same x).mpr m) y ((same y).mpr n))
  exact ⟨good,unique r c _ _ (sorted r c xs ok) (sorted r c ys good)
    (fun x => by rw [member_sort,member_sort,same])⟩

def pairs (xs : List Entry) := xs.bind fun x => xs.map fun y => (key x,key y)

theorem sort_local (s : Relation) (xs : List Entry)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, r (key x,key y) = s (key x,key y)) :
    sort r xs = sort s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sort,sort,ih (fun u m v n => same u (.tail _ m) v (.tail _ n))]
    have eq (ys : List Entry) (sub : ∀ y ∈ ys, y ∈ xs) : place r x ys = place s x ys := by
      induction ys with
      | nil => rfl
      | cons y ys ih =>
        rw [place,place,same x (.head _) y (.tail _ (sub y (.head _))),
          ih (fun z k => sub z (.tail _ k))]
    exact eq _ (fun y m => (member_sort ..).mp m)
end Chain

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
