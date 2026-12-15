import Audit.BookOrderCompactPostingIdentityDocuments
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

variable {I : Type} [DecidableEq I] (choices : I → List String)

def put (i : I) (s : String) (f : I → String) : I → String :=
  fun j => if j = i then s else f j

def enumerate : List I → List (I → String)
  | [] => [fun _ => ""]
  | i :: is => (choices i).bind fun s => (enumerate is).map (put i s)

theorem chosen (is : List I) (f : I → String) (m : f ∈ enumerate choices is) :
    ∀ i ∈ is, f i ∈ choices i := by
  induction is generalizing f with
  | nil => simp
  | cons i is ih =>
    obtain ⟨s,h,u⟩ := (Consistency.Composition.member_bind ..).mp m
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp u
    intro j e
    by_cases same : j = i
    · subst j; simpa [put] using h
    rcases List.mem_cons.mp e with w|w
    · contradiction
    simpa [put,same] using ih g k j w

theorem construct (is : List I) (f : I → String) (h : ∀ i, f i ∈ choices i) :
    ∃ g ∈ enumerate choices is, ∀ i ∈ is, g i = f i := by
  induction is with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons i is ih =>
    obtain ⟨g,k,v⟩ := ih
    refine ⟨put i (f i) g,(Consistency.Composition.member_bind ..).mpr
      ⟨_,h i,List.mem_map_of_mem _ k⟩,?_⟩
    intro j m
    by_cases e : j = i
    · simp [put,e]
    rcases List.mem_cons.mp m with u|u
    · contradiction
    simp [put,e,v j u]

theorem enumerate_exact (is : List I) (all : ∀ i, i ∈ is) (f : I → String) :
    f ∈ enumerate choices is ↔ ∀ i, f i ∈ choices i := by
  constructor
  · intro h i
    exact chosen choices is f h i (all i)
  intro h
  obtain ⟨g,k,u⟩ := construct choices is f h
  exact (show g = f from funext (fun i => u i (all i))) ▸ k

end IdentityCheck
end Posting
end History
end Obligations.Audit.FiniteConsistency
