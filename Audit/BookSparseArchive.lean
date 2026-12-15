import Audit.BookSparsePreserve
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

open Intake Intake.OriginTrace Intake.OriginTrace.Capital Origin Sales.Timed
open BookSuretyPayment BookChronology
variable {P B : Type} [DecidableEq P] [DecidableEq B]

variable {T : Type} (plans : I → Fragment K V T sarbash)
  (A Bank : Type) [DecidableEq A] [DecidableEq Bank]
  (k : Desk.Register) (rule : PolicyByFacts) (g : Question → Reply)

def extension :=
  ∃ f o, Atlas.serves A Bank k rule f ∧
    (∀ q, protectedBy A rule q → f q = g q) ∧ runs plans f o

theorem finite_extension (h : Atlas.serves A Bank k rule g) :
    extension plans A Bank k rule g ↔
      ∀ ids : List (Index plans), solves (entries plans) (protectedBy A rule) g (fun z => z ∈ ids) := by
  have ok : sound g := by obtain ⟨_,_,a,_⟩ := h; exact a
  rw [← all_histories plans _ _ ok]
  constructor
  · rintro ⟨f,o,⟨_,_,soundF,_⟩,keep,all⟩
    exact ⟨f,o,soundF,keep,all⟩
  rintro ⟨f,o,soundF,keep,all⟩
  exact ⟨f,o,preserve _ _ _ h soundF keep,keep,all⟩

theorem unrestricted_addition (h : Atlas.serves A Bank k rule g) (fallback : Ledger V T)
    (safe : aligned (entries plans) (protectedBy A rule) g) :
    ∃ o, runs plans g o := by
  have ok : sound g := by obtain ⟨_,_,a,_⟩ := h; exact a
  obtain ⟨o,all⟩ := sufficient _ _ _ fallback safe g ok (fun _ _ => rfl)
  exact ⟨o,fun i b hb => (explain_exact _ _ _ _ hb).mpr fun j on =>
    all ⟨i,⟨b,hb⟩,j,on⟩⟩

theorem universal_extension :
    ∃ rule g, Atlas.serves A Bank k rule g ∧
      ∀ {I K T : Type} {V : K → Type} (ps : I → Fragment K V T sarbash),
        extension ps A Bank k rule g ↔
        ∀ ids : List (Index ps), solves (entries ps) (protectedBy A rule) g (fun z => z ∈ ids) := by
  obtain ⟨law,_,each,_⟩ := Atlas.universal A
  obtain ⟨a,all⟩ := each Bank k
  exact ⟨a,_,all minimum,fun ps => finite_extension ps A Bank k a _ (all minimum)⟩

end Obligations.Audit.BookFill.Sparse
