import Audit.BookTraceLoanCover
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Normal
variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (mode : Mode) (v : View)

open BookBands
abbrev History (cs : J → Contract) :=
  Σ j : J, {xs : List Entry // ∀ a ∈ xs, a ∈ (cs j).actions}

def version (x : History cs) := {cs x.1 with actions := x.2.val}
def sourceOf (x : History cs) := atFile x.1

def label {α β : Type} : (xs : List α) → (∀ a ∈ xs, β) → List β
  | [],_ => []
  | a::xs,f => f a (by simp) :: label xs (fun x h => f x (List.mem_cons_of_mem _ h))

theorem labelled {α β : Type} (xs : List α) (f : ∀ a ∈ xs, β) (a : α) (h : a ∈ xs) :
    f a h ∈ label xs f := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [label]
    rcases List.mem_cons.mp h with e|m
    · subst b; exact List.Mem.head _
    exact List.mem_cons_of_mem _ (ih (fun x p => f x (List.mem_cons_of_mem _ p)) m)

def family (j : J) : List (History cs) :=
  label (selections (cs j).actions) fun xs h => ⟨j,xs,selected h⟩

def families : List J → List (History cs)
  | [] => []
  | j::js => family cs j ++ families js

theorem included (js : List J) (j : J) (h : j ∈ js) (a : History cs) (m : a ∈ family cs j) :
    a ∈ families cs js := by
  induction js with
  | nil => simp at h
  | cons k js ih =>
    rw [families,concat_mem]
    rcases List.mem_cons.mp h with e|mem
    · subst k; exact Or.inl m
    exact Or.inr (ih mem)

theorem represents (js : List J) (all : ∀ j, j ∈ js) (x : History cs) :
    ∃ k ∈ families cs js, sourceOf atFile cs k = sourceOf atFile cs x ∧
      clean (version cs k) = clean (version cs x) := by
  rcases x with ⟨j,ys,h⟩
  obtain ⟨zs,mem,eq,_⟩ := finite_support (fun _ => 0) _ _ h
  refine ⟨⟨j,zs,selected mem⟩,included cs js j (all j) _ ?_,rfl,?_⟩
  · exact labelled _ (fun xs p => (⟨j,xs,selected p⟩ : History cs)) zs mem
  simp only [version,clean,(arrange_exact _ _).mpr eq]

def audit (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J) :=
  screen fs held (sourceOf atFile cs) (version cs) mode v test ids (families cs js)

theorem catalogue_exact (test : (I → Cash → Nat) → Bool) (ids : List I) (js : List J)
    (allFiles : ∀ i, i ∈ ids) (allContracts : ∀ j, j ∈ js) :
    audit fs held atFile cs mode v test ids js = true ↔
      consistent fs held (sourceOf atFile cs) (version cs) mode v (fun x => test x = true) :=
  representative _ _ _ _ _ _ _ _ _ allFiles (represents atFile cs js allContracts)

end Normal

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
