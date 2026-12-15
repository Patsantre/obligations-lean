import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapRanges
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

variable (old new : Snapshot P)
def reads : List (Entry P) → List (Deed P) → Prop
  | [], [] => True
  | row :: rows, d :: ds => matchesEntry new row d ∧ reads rows ds
  | _, _ => False

def bounded (ds : List (Deed P)) :=
  ∀ d ∈ ds, new.input.seen.before (date d) = false → (scope d).hi ≤ ceiling old new d

def readings : List (Entry P) → List (List (Deed P))
  | [] => [[]]
  | row :: rows =>
    let tail := readings rows
    (options old new row).bind fun d => tail.map (List.cons d)

theorem readings_exact (rows : List (Entry P)) (ds : List (Deed P)) (h : bounded old new ds) :
    ds ∈ readings old new rows ↔ reads new rows ds := by
  induction rows generalizing ds with
  | nil => cases ds <;> simp [reads,readings]
  | cons row rows ih =>
    cases ds with
    | nil => simp [readings,Consistency.Composition.member_bind,List.mem_map,reads]
    | cons d ds =>
      rw [reads,← options_exact old new row d (h _ (.head _)),
        ← ih ds (fun x m => h x (.tail _ m))]
      simp [readings,Consistency.Composition.member_bind,List.mem_map,and_assoc]

theorem sameScope (row : Entry P) (d e : Deed P)
    (u : matchesEntry new row d) (v : matchesEntry new row e) (eq : scope d = scope e) : d = e := by
  cases row with
  | fixed a =>
    change a = d at u
    exact u.symm.trans v
  | partialScope =>
    obtain ⟨x,_,_,rfl⟩ := u
    obtain ⟨y,_,_,rfl⟩ := v
    rw [(placed ..).1,(placed ..).1] at eq
    rw [eq]

theorem sameReading (rows : List (Entry P)) (ds es : List (Deed P))
    (u : reads new rows ds) (v : reads new rows es) (eq : ds.map scope = es.map scope) : ds = es := by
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
        rw [sameScope _ _ _ _ u.1 v.1 eq.1,ih _ _ u.2 v.2 eq.2]

def missingLimit : Entry P → Bool
  | .partialScope d _ none => new.input.seen.before (date d)
  | _ => false

end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
