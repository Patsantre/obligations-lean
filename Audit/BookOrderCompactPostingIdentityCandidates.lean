import Audit.BookOrderCompactPostingIdentityEnumeration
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)

variable (old new : Snapshot P)

local notation "cs" => catalog files old new js
local notation "ts" => subjects old ++ subjects new
local notation "ds" => references files js watch eqs qs es
local notation "indices" => sources files js

def candidates (x : Source files) :=
  ((obligations old ++ obligations new).filter fun c =>
    decide (c = sale files x c.target.duty)).map (fun c => c.target.duty)

theorem candidates_exact (x : Source files) (id : String) :
    id ∈ candidates files old new x ↔
      sale files x id ∈ obligations old ++ obligations new := by
  constructor
  · intro h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,e⟩ := List.mem_filter.mp m
    exact (of_decide_eq_true e) ▸ k
  intro h
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩

def consistent := checkIndex cs (ts) ds

def supportedBy (f : Source files → String) :=
  (∃ g, faithful cs (ts) ds g) ∧
  ∀ x, sale files x (f x) ∈ obligations old ++ obligations new

def distinct {I : Type} [DecidableEq I] : List I → List I
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem mem_distinct {I : Type} [DecidableEq I] (x : I) (xs : List I) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [distinct]
    split
    · next e =>
        rw [ih,List.mem_cons]
        exact ⟨Or.inr,fun h => h.elim (fun v => v.symm ▸ e) id⟩
    rw [List.mem_cons,ih,List.mem_cons]

variable [DecidableEq (Source files)]
def proposals :=
  if consistent files watch eqs js qs es old new then
    enumerate (fun x => distinct (candidates files old new x)) (distinct indices) else []

theorem proposals_exact (cj : ∀ j, j ∈ js) (f : Source files → String) :
    f ∈ proposals files watch eqs js qs es old new ↔
      supportedBy files watch eqs js qs es old new f := by
  simp only [proposals,consistent,supportedBy,← exists_index,← candidates_exact]
  split
  · next h =>
      have cover (x : Source files) := (mem_distinct _ _).mpr (sources_all files js cj x)
      rw [enumerate_exact _ _ cover,and_iff_right h]
      simp only [mem_distinct]
  · next h => simp [h]

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
