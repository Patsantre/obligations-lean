import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleParts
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

inductive Row (P : Type) where
  | single (record : Entry P)
  | scattered (template : Deed P) (evidence : Evidence)

variable (old new : Snapshot P)
def fragments (d : Deed P) (xs : List Portion) := xs.map fun x => place x d

theorem scopes (d : Deed P) (xs : List Portion) : (fragments d xs).map scope = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change scope (place x d) :: (fragments d xs).map scope = _
    rw [(placed ..).1,ih]

def explainsRow : Row P → List (Deed P) → Prop
  | .single row, ds => ∃ d, matchesEntry new row d ∧ ds = [d]
  | .scattered d e, ds => ∃ xs, canonicalSet xs ∧ consistent e xs ∧
      (new.input.seen.before (date d) = true → ∀ x ∈ xs, x.hi ≤ e.futureLimit.getD 0) ∧
      ds = fragments d xs

def candidates : Row P → List (List (Deed P))
  | .single row => (options old new row).map fun d => [d]
  | .scattered d e => (choices e (bound old new d e.futureLimit)).map (fragments d)

theorem row_exact (row : Row P) (ds : List (Deed P)) (h : bounded old new ds) :
    ds ∈ candidates old new row ↔ explainsRow new row ds := by
  cases row with
  | single r =>
    rw [candidates,List.mem_map,explainsRow]
    constructor
    · rintro ⟨d,k,rfl⟩
      exact ⟨d,(options_exact _ _ _ _ (h d (.head _))).mp k,rfl⟩
    rintro ⟨d,k,rfl⟩
    exact ⟨d,(options_exact _ _ _ _ (h d (.head _))).mpr k,rfl⟩
  | scattered d e =>
    rw [candidates,List.mem_map,explainsRow]
    constructor
    · rintro ⟨xs,k,rfl⟩
      obtain ⟨u,v,b⟩ := (choices_exact ..).mp k
      exact ⟨xs,u,v,fun t => by simpa [bound,t] using b,rfl⟩
    rintro ⟨xs,u,v,b,rfl⟩
    refine ⟨xs,(choices_exact ..).mpr ⟨u,v,?_⟩,rfl⟩
    rw [bound]
    split
    · exact b (by assumption)
    next t =>
      intro x m
      have k := h (place x d) (List.mem_map_of_mem (fun y => place y d) m)
      obtain ⟨s,a,c⟩ := placed x d
      simp only [s,a,ceiling,c] at k
      exact k (Bool.eq_false_iff.mpr t)

def needs : Row P → Bool
  | .single r => missingLimit new r
  | .scattered d e => new.input.seen.before (date d) && e.futureLimit.isNone

theorem sameRow (row : Row P) (ds es : List (Deed P)) (u : explainsRow new row ds)
    (v : explainsRow new row es) (eq : ds.map scope = es.map scope) : ds = es := by
  cases row with
  | single r =>
    obtain ⟨d,a,rfl⟩ := u
    obtain ⟨e,b,rfl⟩ := v
    simp at eq
    rw [sameScope _ _ _ _ a b eq]
  | scattered d e =>
    obtain ⟨xs,_,_,_,rfl⟩ := u
    obtain ⟨ys,_,_,_,rfl⟩ := v
    rw [scopes,scopes] at eq
    rw [eq]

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
