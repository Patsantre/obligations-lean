import Audit.BookSparseShortest
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

open Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable {T : Type} (ps : I → Fragment K V T sarbash)
  (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
  (rule : PolicyByFacts)

def improved :=
  ∃ g o, Atlas.serves P B k rule g ∧ runs ps g o ∧
    (∀ q, protectedBy P rule q → saved base g q) ∧
    (∀ q, required q → saved base g q) ∧
    minimalChange (entries ps) base g ∧
    ∀ q, g q ≠ base q → ∃ ids qs, explanation (entries ps) base g q ids qs

theorem reconstruction (h : Atlas.serves P B k rule base) :
    improved required base ps P B k rule ↔
      ∀ ids : List (Index ps), solves (entries ps)
        (lock (protectedBy P rule) (fun q => q ∈ relevant (entries ps) required ids))
        base (fun i => i ∈ ids) := by
  have ok : sound base := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [← finite_locks _ _ _ ok required]
  constructor
  · rintro ⟨g,o,⟨_,_,safe,_⟩,run,keep,extra,_⟩
    exact (joined_exact ..).mp ⟨g,o,safe,fun q m => m.elim (keep q) (extra q),run⟩
  intro good
  obtain ⟨g,o,safe,keep,all,best⟩ := optimal _ _ _ ok good
  have savedAll (q) (m : protectedBy P rule q) : g q = base q := keep q (.inl m)
  refine ⟨g,o,preserve _ _ _ h safe savedAll,?_,savedAll,fun q m => keep q (.inr m),
    best,fun q => explain _ _ _ q ok safe all best⟩
  intro i b hb
  exact (explain_exact _ _ _ _ hb).mpr fun j on => all ⟨i,⟨b,hb⟩,j,on⟩

theorem universal :
    ∃ rule base, Atlas.serves P B k rule base ∧
      ∀ {I K T : Type} {V : K → Type} (ps : I → Fragment K V T sarbash)
        (required : Question → Prop),
        improved required base ps P B k rule ↔
        ∀ ids : List (Index ps), solves (entries ps)
          (lock (protectedBy P rule) (fun q => q ∈ relevant (entries ps) required ids))
          base (fun i => i ∈ ids) := by
  obtain ⟨rule,g,h,_⟩ := universal_extension P B k
  exact ⟨rule,g,h,fun ps required => reconstruction required g ps P B k rule h⟩
end Revision
end Obligations.Audit.BookFill.Sparse
