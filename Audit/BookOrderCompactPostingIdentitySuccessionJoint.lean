import Audit.BookOrderCompactPostingIdentitySuccessionClaims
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)


variable (reg : Register P) (prior revised : List (Demand P))
local notation "first" => addClaims old prior
local notation "second" => addClaims new revised

def compatibleClaims (f : Source files → String) (xs : List Adjustment) :=
  validBook reg old prior ∧ validBook reg new revised ∧
  solution files watch eqs js qs es first second f xs

variable [DecidableEq (Source files)]
def searchAll : Except Issue (List Adjustment × List (Source files → String)) := do
  let a ← examineBook reg old prior
  let b ← examineBook reg new revised
  let result ← (search files watch eqs js qs es first second).mapError Issue.ledger
  return (result.1,if a && b then result.2 else [])

theorem accepted (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, searchAll files watch eqs js qs es old new reg prior revised = .ok (xs,fs) ∧ f ∈ fs) ↔
      examineBook reg old prior = .ok true ∧ examineBook reg new revised = .ok true ∧
      ∃ fs, search files watch eqs js qs es first second = .ok (xs,fs) ∧ f ∈ fs := by
  cases a : examineBook reg old prior with
  | error e => simp [searchAll,a,bind,Except.bind]
  | ok x =>
    cases b : examineBook reg new revised with
    | error e => simp [searchAll,a,b,bind,Except.bind]
    | ok y =>
      cases h : search files watch eqs js qs es first second with
      | error e => simp [searchAll,a,b,h,Except.mapError,bind,Except.bind]
      | ok p =>
        rcases p with ⟨ys,fs⟩
        cases x <;> cases y <;> simp [searchAll,a,b,h,Except.mapError,bind,Except.bind,pure,Except.pure]

theorem joint105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, searchAll files watch eqs js qs es old new reg prior revised = .ok (xs,fs) ∧ f ∈ fs) ↔
      compatibleClaims files watch eqs js qs es old new reg prior revised f xs := by
  rw [accepted,book_exact,book_exact,search105 _ _ _ _ _ _ _ _ cj cq ce]
  rfl

end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
