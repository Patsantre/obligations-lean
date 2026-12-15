import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleMissingSearch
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
namespace Missing

def emptyMask : Nat → Mask
  | 0 => []
  | n+1 => false :: emptyMask n

theorem empty_length (n : Nat) : (emptyMask n).length = n := by
  induction n <;> simp_all [emptyMask]

theorem empty_subset (m : Mask) : subset (emptyMask m.length) m := by
  rw [← sub_exact]
  induction m <;> simp_all [emptyMask,sub]

theorem noExtras (blocks : List (List (Row P))) :
    supplement blocks (emptyMask blocks.length) = [] := by
  induction blocks <;> simp_all [emptyMask,supplement]

structure Report where
  alternatives : List Mask
  sufficient : Bool
  minima : List Mask
  required : List Nat

def summarize (n : Nat) (all : List Mask) : Report :=
  ⟨all,decide (emptyMask n ∈ all),reduce all,(List.range n).filter (necessary all)⟩

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (known : List (Row P)) (guesses : List (List (Row P)))
variable (prior revised : List (Demand P))

local notation "solves" => Bundle.solution files watch eqs js qs es old new kind
local notation "pool" => viable files watch eqs js qs es old new kind known guesses prior revised
local notation "fitsCase" => explainsCase files watch eqs js qs es old new kind known guesses prior revised
local notation "least" => minimalCase files watch eqs js qs es old new kind known guesses prior revised

def incomplete := (known ++ guesses.join).any (needs new)

def accurate (out : Report) :=
  (∀ m, m ∈ out.alternatives ↔ fitsCase m) ∧
  (out.sufficient = true ↔ ∃ ds f xs, solves known prior revised ds f xs) ∧
  (∀ m, m ∈ out.minima ↔ least m) ∧
  (∀ i, i ∈ out.required ↔ i ∈ List.range guesses.length ∧ (∃ m, fitsCase m) ∧
    ∀ m, fitsCase m → uses m i) ∧
  (∀ m, fitsCase m → ∃ b ∈ out.minima, subset b m)

variable [DecidableEq (Source files)]
def assess : Option Report :=
  if incomplete new known guesses then none else some (summarize guesses.length pool)

theorem report105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    match assess files watch eqs js qs es old new kind known guesses prior revised with
    | none => ∃ r ∈ known ++ guesses.join, needs new r = true
    | some out => accurate files watch eqs js qs es old new kind known guesses prior revised out := by
  have v := viable105 files watch eqs js qs es old new kind known guesses prior revised cj cq ce
  rw [assess]
  by_cases k : incomplete new known guesses = true
  · rw [if_pos k]
    exact List.any_eq_true.mp k
  rw [if_neg k]
  refine ⟨v,?_,minimal105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce,?_,fun m e => descend pool m ((v m).mpr e)⟩
  · simp only [summarize,decide_eq_true_eq,v,explainsCase,empty_length,noExtras,List.append_nil,true_and]
  intro i
  simp only [summarize,List.mem_filter,necessary105 _ _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]

end Missing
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
