import Audit.BookOrderMixedResults
import Audit.SetoffStages
import Audit.SetoffOrderAgreement
import Audit.SetoffPostingConsistency
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

abbrev Stages (P : Type) := List (Stage P)
def delivery (n : String) (t : Moment) := extra t 0 (digits n.data)
def decision (n : String) (atTime effect : Moment) :=
  extra atTime 2 (pack (digits n.data) (pack effect.day effect.withinDay))
def event (s : Stage P) := decision s.notice.id s.decision s.effective

theorem decision_exact (n m : String) (t u e f : Moment) :
    decision n t e = decision m u f ↔ t = u ∧ n = m ∧ e = f := by
  cases e; cases f
  simp [decision,extra_inj,pack_inj]
  have eq : digits n.data = digits m.data ↔ n = m :=
    ⟨fun h => congrArg String.mk (digits_inj _ _ h),fun h => h ▸ rfl⟩
  simp [eq]

theorem pick_mem {xs ys : Stages P} {x : Stage P} (p : Pick xs x ys) (z : Stage P) :
    z ∈ xs ↔ z = x ∨ z ∈ ys := by
  induction p with
  | head => simp
  | later _ _ _ ih => simp only [List.mem_cons,ih,or_left_comm]

theorem order_mem {xs ys : Stages P} (p : StageOrder xs ys) (z : Stage P) : z ∈ xs ↔ z ∈ ys := by
  induction p with
  | nil => rfl
  | next pick _ ih => rw [pick_mem pick,ih,List.mem_cons]

theorem sourced (b : Discharge.Book String P) (ns : List (Setoff.Notice P)) (seen : Moment)
    {xs ys : Stages P} (h : noticeStages b ns seen = .ok xs)
    (ord : StageOrder (byDecision xs) ys) : SetoffStages.FromList seen ns ys :=
  fun s m => SetoffStages.ordered seen ns b xs h s ((order_mem ord s).mpr m)

def edges (xs : Stages P) := xs.bind fun x => xs.map fun y => (event x,event y)
def aligned (r : Relation) : Stages P → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !r (event y,event x)) && aligned r xs

theorem local_order (f g : Relation) (xs : Stages P)
    (eq : ∀ x ∈ xs, ∀ y ∈ xs, f (event x,event y) = g (event x,event y)) :
    aligned f xs = aligned g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [aligned,aligned,ih (fun u m v n => eq u (.tail _ m) v (.tail _ n))]
    have h : xs.all (fun y => !f (event y,event x)) = xs.all (fun y => !g (event y,event x)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h y m => (congrArg not (eq y (.tail _ m) x (.head _))).symm.trans (h y m),
        fun h y m => (congrArg not (eq y (.tail _ m) x (.head _))).trans (h y m)⟩
    rw [h]

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
