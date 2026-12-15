import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleVerdict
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (rows : List (Row P))
variable (prior revised : List (Demand P))
local notation "auditOne" => evaluate files watch eqs js qs es old new kind
local notation "legal" => Archive.complete files watch eqs js qs es old new kind

def includesUnit (row unit : Nat) (ds : Batch P) :=
  (ds.get? row).map fun chunk => selectedUnit (chunk.map scope) unit

def assignedUnit (row unit : Nat) (b : Bool) (ds : Batch P) :=
  ∃ chunk, ds.get? row = some chunk ∧ ((∃ d ∈ chunk, inside (scope d) unit) ↔ b = true)

theorem includes_exact (row unit : Nat) (ds : Batch P) (b : Bool) :
    includesUnit row unit ds = some b ↔ assignedUnit row unit b ds := by
  cases h : ds.get? row with
  | none => simp [includesUnit,assignedUnit,h]
  | some chunk =>
    have eq : selectedUnit (chunk.map scope) unit = true ↔ ∃ d ∈ chunk, inside (scope d) unit := by
      simp only [selectedUnit,List.any_eq_true,List.mem_map,decide_eq_true_eq]
      constructor
      · rintro ⟨_,⟨d,m,rfl⟩,k⟩
        exact ⟨d,m,k⟩
      rintro ⟨d,m,k⟩
      exact ⟨_,⟨d,m,rfl⟩,k⟩
    simp only [includesUnit,assignedUnit,h,Option.map_some,Option.some.injEq,exists_eq_left]
    constructor
    · intro k
      obtain rfl := Option.some.inj k
      exact ⟨chunk,rfl,eq.symm⟩
    rintro ⟨_,rfl,u⟩
    apply congrArg some
    change selectedUnit (chunk.map scope) unit = b
    have w := eq.trans u
    cases t : selectedUnit (chunk.map scope) unit <;> cases b <;> simp_all

local notation "admissible" => feasibleReading files watch eqs js qs es old new kind rows prior revised
variable [DecidableEq (Source files)]
local notation "solutions" => accepted files watch eqs js qs es old new kind rows prior revised

def answers (row unit : Nat) := distinct ((solutions).map (includesUnit row unit))

theorem answers105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (row unit : Nat) (b : Bool) :
    some b ∈ answers files watch eqs js qs es old new kind rows prior revised row unit ↔
      ∃ ds, admissible ds ∧ assignedUnit row unit b ds := by
  simp only [answers,mem_distinct,List.mem_map,includes_exact,
    accepted105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]

def forced (row unit : Nat) (b : Bool) :=
  let values := answers files watch eqs js qs es old new kind rows prior revised row unit
  !values.isEmpty && values.all fun x => decide (x = some b)

theorem forced105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (row unit : Nat) (b : Bool) :
    forced files watch eqs js qs es old new kind rows prior revised row unit b = true ↔
      (∃ ds, admissible ds) ∧ ∀ ds, admissible ds → assignedUnit row unit b ds := by
  have eq := accepted105 files watch eqs js qs es old new kind rows prior revised cj cq ce
  let values := answers files watch eqs js qs es old new kind rows prior revised row unit
  have member (x : Option Bool) : x ∈ values ↔ ∃ ds, admissible ds ∧ includesUnit row unit ds = x := by
    simp only [values,answers,mem_distinct,List.mem_map,eq]
  change (!values.isEmpty && values.all (fun x => decide (x = some b))) = true ↔ _
  rw [Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨h,k⟩
    have existsVal : ∃ v, v ∈ values := by
      cases e : values with
      | nil => rw [e] at h; contradiction
      | cons => exact ⟨_,.head _⟩
    obtain ⟨x,m⟩ := existsVal
    obtain ⟨ds,u,_⟩ := (member x).mp m
    exact ⟨⟨ds,u⟩,fun ys v => (includes_exact ..).mp
      (of_decide_eq_true (k _ ((member _).mpr ⟨ys,v,rfl⟩)))⟩
  rintro ⟨⟨ds,u⟩,k⟩
  refine ⟨?_,?_⟩
  · have m := (member _).mpr ⟨ds,u,rfl⟩
    cases e : values with
    | nil => rw [e] at m; cases m
    | cons => rfl
  intro x m
  obtain ⟨ys,v,rfl⟩ := (member x).mp m
  exact decide_eq_true ((includes_exact ..).mpr (k ys v))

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
