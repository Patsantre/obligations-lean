import Audit.BookOrderCompactPostingIdentitySuccessionPathRevisionIndex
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
variable (files : J → Dossier P B)
  {R : Type} (watch : Q → Entry J) (eqs : R → Equation J)
variable [DecidableEq J] (js : List J) (qs : List Q) (es : List R)
variable (old new : Snapshot P) (reg : Register P) (plan : Plan)
local notation "cs" => base old new plan ++ List.bind (sources files js) (paymentsAt files)
local notation "ts" => subjects old ++ subjects new
local notation "ds" => references files js watch eqs qs es

def linked (f : Source files → String) :=
  declared old new reg plan ∧ (∃ g, faithful (cs) (ts) ds g) ∧
  ∀ x, sale files x (f x) ∈ base old new plan

theorem catalogPair (f : Source files → String)
    (h : linked files watch eqs js qs es old new reg plan f)
    (x y : Card P) (u : x ∈ obligations old) (v : y ∈ obligations new)
    (e : code x.target = code y.target) :
    x.target = y.target ∧ y.face = (amountFor plan (code x.target)).getD x.face := by
  obtain ⟨k,⟨g,G⟩,_⟩ := h
  have indexed (c : Card P) (m : c ∈ base old new plan) :=
    G.1 c (List.mem_append_of_mem_left _ m)
  have a := indexed x (List.mem_append_of_mem_left _ u)
  cases z : amountFor plan (code x.target) with
  | none =>
    have w := indexed y (List.mem_append_of_mem_right _ (List.mem_filter.mpr
      ⟨v,by rw [← e,z]; rfl⟩))
    rw [e,w] at a
    cases a
    exact ⟨rfl,rfl⟩
  | some n =>
    obtain ⟨b,_,codeB,l,r⟩ := k.1 _ (selected _ _ _ z)
    have w := indexed _ (List.mem_append_of_mem_left _ l)
    change code b.source.target = code x.target at codeB
    rw [codeB,a] at w
    have eq := Option.some.inj w
    obtain ⟨j,J⟩ := k.2
    have p := J.1 _ r
    change j (code b.source.target) = some (resize b n).source at p
    rw [codeB,e,J.1 _ v] at p
    have yEq := Option.some.inj p
    rw [yEq,eq]
    exact ⟨rfl,rfl⟩

def choices (x : Source files) :=
  ((base old new plan).filter fun c => decide (c = sale files x c.target.duty)).map (·.target.duty)

theorem choices_exact (x : Source files) (id : String) :
    id ∈ choices files old new plan x ↔ sale files x id ∈ base old new plan := by
  constructor
  · intro h
    obtain ⟨c,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨k,e⟩ := List.mem_filter.mp m
    exact (of_decide_eq_true e) ▸ k
  intro h
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true rfl⟩,rfl⟩

variable [DecidableEq (Source files)]
def links :=
  if verified old new reg plan && checkIndex (cs) (ts) ds then
    enumerate (fun x => distinct (choices files old new plan x)) (distinct (sources files js)) else []

theorem links_exact (cj : ∀ j, j ∈ js) (f : Source files → String) :
    f ∈ links files watch eqs js qs es old new reg plan ↔
      linked files watch eqs js qs es old new reg plan f := by
  simp only [links,linked,← verified_exact,← exists_index,← choices_exact,Bool.and_eq_true]
  split
  · next h =>
      have cover (x : Source files) := (mem_distinct _ _).mpr (sources_all files js cj x)
      rw [enumerate_exact _ _ cover]
      simp only [mem_distinct,h.1,h.2,true_and]
  · next h =>
      simp only [List.not_mem_nil,false_iff]
      exact fun k => h ⟨k.1,k.2.1⟩

end Revision
end Path
end Succession
end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
