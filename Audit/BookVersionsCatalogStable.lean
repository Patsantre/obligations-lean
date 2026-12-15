import Audit.BookVersionsCatalogExtend
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

local notation "A" => addOpen src
local notation "L" => retainLocks (P := P) (r := r) lock

theorem same_recorded :
    recorded A L = recorded src lock := by
  funext k v
  apply propext
  constructor
  · rintro ⟨i,e,b,p⟩
    cases i with
    | inl i => exact ⟨i,e,b,p⟩
    | inr s => exact (never_frozen src lock s b).elim
  rintro ⟨i,e,b,p⟩
  exact ⟨.inl i,e,b,p⟩

theorem same_observed :
    observed A = observed src := by
  funext k v
  apply propext
  constructor
  · rintro ⟨i,n,e,h,p⟩
    cases i with
    | inl i => exact ⟨i,n,e,h,p⟩
    | inr s => exact Option.noConfusion (s.property.2.2.2.symm.trans h)
  rintro ⟨i,n,e,h,p⟩
  exact ⟨.inl i,n,e,h,p⟩

theorem unchanged_policy :
    derive A L = derive src lock := by
  let build := fun (court : Question → Option Nat → Prop) (bank : Question → Int → Prop) =>
    letI : ∀ k, Decidable (∃ x, court k x) := fun _ => Classical.propDecidable _
    letI : ∀ k, Decidable (∃ v, bank k v) := fun _ => Classical.propDecidable _
    (⟨fun k => if h : ∃ x, court k x then h.choose else (defaultPolicy P r).court k,
      fun k => if h : ∃ v, bank k v then h.choose.toNat else 0⟩ : PolicyByFacts)
  change build (recorded A L) (observed A) = build (recorded src lock) (observed src)
  rw [same_recorded,same_observed]

theorem extended_check (cases : I → Source P r) (held : I → Bool)
    (data : ready cases (fun i => held i = true)) (ids : List I) (cover : ∀ i, i ∈ ids) :
    diagnose (fun i => row (cases i) (held i)) ids = none ↔
      uniform (addOpen cases) (retainLocks (fun i => held i = true)) := by
  rw [extension cases _ data,check_exact cases held data ids cover]

end Catalog

end Obligations.Audit.BookFill.Versions
