import Audit.BookEnumerateAudit
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open BookBasis
variable {K : Type} {V : K → Type} [∀ k, DecidableEq (V k)]

def disputed (xs : List (Report K V)) (k : K) :=
  xs.any fun f => xs.any fun g => !(agreesAt f g k)

def fields (ks : List K) (rows : Paragraph → List (Report K V)) :=
  ks.filter (disputed ((table rows).bind id))

theorem fields_exact (ks : List K) (rows : Paragraph → List (Report K V)) (k : K) :
    k ∈ fields ks rows ↔ k ∈ ks ∧ ∃ f ∈ (table rows).bind id,
      ∃ g ∈ (table rows).bind id, clash f g k := by
  have eq (f g : Report K V) : (!agreesAt f g k) = true ↔ clash f g k := by
    have h := compareAt f g k
    cases e : agreesAt f g k <;> simp [e] at h ⊢ <;> simp [h]
  simp only [fields,List.mem_filter,disputed,List.any_eq_true,eq]

theorem enough (ks : List K) (all : ∀ k, k ∈ ks) (rows : Paragraph → List (Report K V)) :
    covered rows (fields ks rows) := by
  rintro f m g b ⟨k,h⟩
  exact ⟨k,(fields_exact ..).mpr ⟨all k,f,m,g,b,h⟩,h⟩

theorem reduced (ks : List K) (rows : Paragraph → List (Report K V))
    (ok : covered rows ks) : covered rows (fields ks rows) := by
  intro f m g b h
  obtain ⟨k,u,hit⟩ := ok f m g b h
  exact ⟨k,(fields_exact ..).mpr ⟨u,f,m,g,b,hit⟩,hit⟩

end Obligations.Audit.BookEnumerate
