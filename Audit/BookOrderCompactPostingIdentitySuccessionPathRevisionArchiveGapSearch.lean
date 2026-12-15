import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionArchiveGapReadings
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → FiniteConsistency.Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (kind : DebtId → ClaimTransfer.Character) (rows : List (Entry P))
variable (prior revised : List (Demand P))
local notation "auditOne" => evaluate files watch eqs js qs es old new kind
local notation "legal" => Archive.complete files watch eqs js qs es old new kind

def solution (ds : List (Deed P)) (f : Source files → String) (xs : List Adjustment) :=
  reads new rows ds ∧ legal ds prior revised f xs

def feasibleReading (ds : List (Deed P)) :=
  ∃ f xs, solution files watch eqs js qs es old new kind rows prior revised ds f xs

def successful {I : Type} : Except Issue (Option (List Adjustment × List (I → String))) → Bool
  | .ok (some (_, _ :: _)) => true
  | _ => false

theorem success_exact {I : Type} (out : Except Issue (Option (List Adjustment × List (I → String)))) :
    successful out = true ↔ ∃ f xs fs, out = .ok (some (xs,fs)) ∧ f ∈ fs := by
  cases out with
  | error => simp [successful]
  | ok o =>
    cases o with
    | none => simp [successful]
    | some p =>
      rcases p with ⟨xs,fs⟩
      cases fs with
      | nil => simp [successful,and_assoc]
      | cons f fs => exact ⟨fun _ => ⟨f,xs,_,rfl,.head _⟩,fun _ => rfl⟩

variable [DecidableEq (Source files)]
def attempts := (readings old new rows).map fun ds => (ds,auditOne ds prior revised)
def accepted :=
  ((attempts files watch eqs js qs es old new kind rows prior revised).filter
    fun p => successful p.2).map Prod.fst

theorem search105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (ds : List (Deed P)) (f : Source files → String) (xs : List Adjustment) :
    (∃ fs, (ds,Except.ok (some (xs,fs))) ∈
      attempts files watch eqs js qs es old new kind rows prior revised ∧ f ∈ fs) ↔
      solution files watch eqs js qs es old new kind rows prior revised ds f xs := by
  have b (h : legal ds prior revised f xs) : bounded old new ds :=
    fun d m => historyBound _ _ _ _ h.1 h.2.1 h.2.2.1 d m
  constructor
  · rintro ⟨fs,m,k⟩
    obtain ⟨ys,u,e⟩ := List.mem_map.mp m
    have eq : ys = ds := congrArg Prod.fst e
    subst ys
    have h := (evaluate105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mp
      ⟨fs,show auditOne ds prior revised = _ from congrArg Prod.snd e,k⟩
    exact ⟨(readings_exact _ _ _ _ (b h)).mp u,h⟩
  rintro ⟨m,h⟩
  obtain ⟨fs,e,k⟩ := (evaluate105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce f xs).mpr h
  exact ⟨fs,List.mem_map.mpr ⟨ds,(readings_exact _ _ _ _ (b h)).mpr m,by simp [e]⟩,k⟩

theorem accepted105 (cj : ∀ j, j ∈ js) (cq : ∀ q, q ∈ qs) (ce : ∀ i, i ∈ es)
    (ds : List (Deed P)) :
    ds ∈ accepted files watch eqs js qs es old new kind rows prior revised ↔
      feasibleReading files watch eqs js qs es old new kind rows prior revised ds := by
  simp only [feasibleReading,← search105 _ _ _ _ _ _ _ _ _ _ _ _ cj cq ce]
  constructor
  · intro h
    obtain ⟨⟨ys,out⟩,m,e⟩ := List.mem_map.mp h
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    change ys = ds at e
    subst ys
    obtain ⟨f,xs,fs,w,k⟩ := (success_exact ..).mp v
    change out = _ at w
    subst out
    exact ⟨f,xs,fs,u,k⟩
  rintro ⟨f,xs,fs,m,k⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,(success_exact ..).mpr ⟨f,xs,fs,rfl,k⟩⟩,rfl⟩

end Gap
end Archive
end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
