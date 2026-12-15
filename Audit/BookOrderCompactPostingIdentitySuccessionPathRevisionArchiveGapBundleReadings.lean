import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleRow
namespace Obligations.Audit.FiniteConsistency
open BookFill BookFill.Sales BookFill.Sales.Timed BookFill.Sales.Timed.OrderAudit
open Timeline Timeline.Slices Timeline.Slices.Vouchers
open FromForm FromForm.Common FromForm.Common.Union.Calendar
open FromForm.Common.Union.Calendar.Court FromForm.Common.Union.Calendar.Court.Recovered

variable {P B J Q : Type} [DecidableEq P] [DecidableEq B]
open Surety (Moment)
open Subsidiary (Portion)
open PortionPartitionConsistency
namespace History
namespace Posting
open Refunds
namespace IdentityCheck
namespace Succession
namespace Path
namespace Revision
namespace Archive
namespace Gap
namespace Bundle
abbrev Batch (P : Type) := List (List (Deed P))

variable (old new : Snapshot P)
def reads : List (Row P) → Batch P → Prop
  | [], [] => True
  | row :: rows, d :: ds => explainsRow new row d ∧ reads rows ds
  | _, _ => False

def readings : List (Row P) → List (Batch P)
  | [] => [[]]
  | row :: rows =>
    let tail := readings rows
    (candidates old new row).bind fun d => tail.map (List.cons d)

theorem readings_exact (rows : List (Row P)) (ds : Batch P) (h : bounded old new ds.join) :
    ds ∈ readings old new rows ↔ reads new rows ds := by
  induction rows generalizing ds with
  | nil => cases ds <;> simp [reads,readings]
  | cons row rows ih =>
    cases ds with
    | nil => simp [readings,Consistency.Composition.member_bind,List.mem_map,reads]
    | cons d ds =>
      rw [reads,← row_exact old new row d (fun x m => h x (List.mem_append_of_mem_left _ m)),
        ← ih ds (fun x m => h x (List.mem_append_of_mem_right _ m))]
      simp [readings,Consistency.Composition.member_bind,List.mem_map,and_assoc]

theorem sameReading (rows : List (Row P)) (ds es : Batch P)
    (u : reads new rows ds) (v : reads new rows es) (eq : ds.map (List.map scope) = es.map (List.map scope)) : ds = es := by
  induction rows generalizing ds es with
  | nil => cases ds <;> cases es <;> simp [reads] at *
  | cons row rows ih =>
    cases ds with
    | nil => cases u
    | cons d ds =>
      cases es with
      | nil => cases v
      | cons e es =>
        rw [reads] at u v
        simp only [List.map_cons,List.cons.injEq] at eq
        rw [sameRow _ _ _ _ u.1 v.1 eq.1,ih _ _ u.2 v.2 eq.2]


end Bundle
end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
