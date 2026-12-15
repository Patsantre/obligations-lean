import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionSearch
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

variable (reg : Register P) (z : Snapshot P) (qs : List (Demand P))
def stage : Except Issue (Option (List (Span P))) := do
  let x ← expandAll reg z (checkpoints reg qs)
  if !x.2 then return none
  let b ← examineBook reg (expandedBook z x.1) qs
  return if b then some x.1 else none

def staged (x : List (Span P)) :=
  aligned reg z (checkpoints reg qs) x ∧ validBook reg (expandedBook z x) qs

theorem stage_exact (ss : List (Span P)) :
    stage reg z qs = .ok (some ss) ↔ staged reg z qs ss := by
  rw [staged,← expanded_exact,← book_exact]
  cases h : expandAll reg z (checkpoints reg qs) with
  | error => simp [stage,h,bind,Except.bind]
  | ok x =>
    rcases x with ⟨x,b⟩
    cases b
    · simp [stage,h,bind,Except.bind,pure,Except.pure]
    by_cases e : x = ss
    · subst x
      cases k : examineBook reg (expandedBook z ss) qs with
      | error => simp [stage,h,k,bind,Except.bind,pure,Except.pure]
      | ok v => cases v <;> simp [stage,h,k,bind,Except.bind,pure,Except.pure]
    cases k : examineBook reg (expandedBook z x) qs with
    | error => simp [stage,h,k,bind,Except.bind,pure,Except.pure,e]
    | ok v => cases v <;> simp [stage,h,k,bind,Except.bind,pure,Except.pure,e]

def withStage {A B : Type} (x : Except Issue (Option A)) (k : A → Except Issue (Option B)) :=
  match x with
  | .error e => Except.error e
  | .ok none => .ok none
  | .ok (some a) => k a

theorem with_exact {A B : Type} (x : Except Issue (Option A)) (k : A → Except Issue (Option B)) (b : B) :
    withStage x k = .ok (some b) ↔ ∃ a, x = .ok (some a) ∧ k a = .ok (some b) := by
  cases x with
  | error => simp [withStage]
  | ok v => cases v <;> simp [withStage]

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
