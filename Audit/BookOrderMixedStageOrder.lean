import Audit.BookOrderMixedStages
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

def sameFiles (xs ys : Stages P) :=
  ∀ id : String, xs.filter (fun s => s.notice.id == id) = ys.filter (fun s => s.notice.id == id)

theorem found {xs ys : Stages P} (files : sameFiles xs ys) (x : Stage P) (m : x ∈ xs) :
    x ∈ ys := by
  have k := files x.notice.id
  have h : x ∈ xs.filter (fun s => s.notice.id == x.notice.id) := List.mem_filter.mpr ⟨m,by simp⟩
  rw [k] at h
  exact (List.mem_filter.mp h).1

theorem ordered_unique {r : Relation} (ok : chronological r) (xs ys : Stages P)
    (files : sameFiles xs ys) (a : aligned r xs = true) (b : aligned r ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases found (xs := y :: ys) (ys := []) (fun i => (files i).symm) y (.head _)
  | cons x xs ih =>
    cases ys with
    | nil => cases found files x (.head _)
    | cons y ys =>
      simp only [aligned,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true'] at a b
      have same : x = y := by
        apply Classical.byContradiction
        intro ne
        have mx := (List.mem_cons.mp (found files x (.head _))).resolve_left ne
        have my := (List.mem_cons.mp (found (xs := y :: ys) (ys := x :: xs)
          (fun i => (files i).symm) y (.head _))).resolve_left (Ne.symm ne)
        have eq : event x = event y := by
          apply Classical.byContradiction
          intro diff
          rcases ok.1.total _ _ diff with u|u
          · rw [b.1 x mx] at u; contradiction
          rw [a.1 y my] at u; contradiction
        have id := ((decision_exact ..).mp eq).2.1
        have flt := files y.notice.id
        simp [List.filter,id] at flt
        exact ne flt.1
      subst y
      apply congrArg (List.cons x)
      refine ih ys ?_ a.2 b.2
      intro id
      have eq := files id
      cases h : x.notice.id == id <;> simpa [List.filter,h] using eq

theorem oneOrder {r : Relation} (ok : chronological r) {xs ys zs : Stages P}
    (a : StageOrder xs ys) (b : StageOrder xs zs) (l : aligned r ys = true) (m : aligned r zs = true) :
    ys = zs :=
  ordered_unique ok ys zs (fun i => ((order_preserves_stages a).2 i).symm.trans
    ((order_preserves_stages b).2 i)) l m

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
