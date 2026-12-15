import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapBundleSearch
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

inductive Finding (P : Type) where
  | needsLimit
  | none
  | unique (ds : Batch P)
  | ambiguous (first second : Batch P)

def another (ds : Batch P) : List (Batch P) → Option (Batch P)
  | [] => none
  | es :: rest => if ds.map (List.map scope) = es.map (List.map scope) then another ds rest else some es

theorem another_exact (ds : Batch P) (all : List (Batch P)) :
    match another ds all with
    | none => ∀ es ∈ all, ds.map (List.map scope) = es.map (List.map scope)
    | some es => es ∈ all ∧ ds.map (List.map scope) ≠ es.map (List.map scope) := by
  induction all with
  | nil => simp [another]
  | cons es rest ih =>
    rw [another]
    by_cases eq : ds.map (List.map scope) = es.map (List.map scope)
    · rw [if_pos eq]
      cases h : another ds rest with
      | none => rw [h] at ih; exact List.forall_mem_cons.mpr ⟨eq,ih⟩
      | some x => rw [h] at ih; exact ⟨.tail _ ih.1,ih.2⟩
    rw [if_neg eq]
    exact ⟨.head _,eq⟩

def classify : List (Batch P) → Finding P
  | [] => .none
  | ds :: rest => match another ds rest with
    | none => .unique ds
    | some es => .ambiguous ds es

variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (rows : List (Row P))
variable (prior revised : List (Demand P))
local notation "auditOne" => evaluate files watch eqs js qs es old new kind
local notation "legal" => Archive.complete files watch eqs js qs es old new kind

local notation "admissible" => feasibleReading files watch eqs js qs es old new kind rows prior revised

def correct : Finding P → Prop
  | .needsLimit => ∃ row ∈ rows, needs new row = true
  | .none => ∀ ds, ¬ admissible ds
  | .unique ds => admissible ds ∧ ∀ ys, admissible ys → ys = ds
  | .ambiguous ds ys => admissible ds ∧ admissible ys ∧ ds.map (List.map scope) ≠ ys.map (List.map scope)

variable [DecidableEq (Source files)]
local notation "solutions" => accepted files watch eqs js qs es old new kind rows prior revised

def decideScopes :=
  if rows.any (needs new) then Finding.needsLimit else classify solutions

theorem decision105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es) :
    correct files watch eqs js qs es old new kind rows prior revised
      (decideScopes files watch eqs js qs es old new kind rows prior revised) := by
  have eq := accepted105 files watch eqs js qs es old new kind rows prior revised cj cq ce
  rw [decideScopes]
  split
  · next h => exact List.any_eq_true.mp h
  cases h : solutions with
  | nil =>
    intro ds u
    have m := (eq ds).mpr u
    rw [h] at m
    cases m
  | cons ds rest =>
    have u := (eq ds).mp (by rw [h]; exact .head _)
    have k := another_exact ds rest
    simp only [classify]
    cases e : another ds rest with
    | some ys =>
      rw [e] at k
      exact ⟨u,(eq ys).mp (by rw [h]; exact .tail _ k.1),k.2⟩
    | none =>
      rw [e] at k
      refine ⟨u,?_⟩
      intro ys v
      have m := (eq ys).mpr v
      rw [h] at m
      rcases List.mem_cons.mp m with rfl|a
      · rfl
      obtain ⟨_,_,p,_⟩ := u
      obtain ⟨_,_,q,_⟩ := v
      exact sameReading new rows ys ds q p (k ys a).symm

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
