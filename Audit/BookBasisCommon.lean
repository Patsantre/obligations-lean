import Audit.BookBasisOptions
namespace Obligations.Audit.BookBasis
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {K : Type} {V : K → Type}

variable {C E H : Type}
  (refs : Paragraph × Unit → Reference C E)
  (t : BookColumns.Table refs H K V)
  (u : Assessment H Unit) (r : Profile)
local notation "T" => BookColumns.plan refs t
local notation "F" => BookColumns.book refs t
local notation "S" => assess u r

variable [∀ k, DecidableEq (V k)]

def covered (rows : Paragraph → List (Report K V)) (ks : List K) :=
  detects ((table rows).bind id) ks

theorem common_exact (active : ∀ q, t.active (q,()) u = true) (rows : Paragraph → List (Report K V))
    (exactRows : lists refs t u r rows) (ks : List K) (enough : covered rows ks)
    (o : Outcome K V) :
    common refs F S o ↔ ∃ xs ∈ search ks (table rows), ∀ f ∈ xs, extendsReport o f := by
  rw [table_exact refs t u r active rows exactRows]
  constructor
  · exact complete ks _ o
  rintro ⟨xs,m,h⟩ row b
  obtain ⟨f,mem,hit⟩ := (sound ks _ enough (table rows)
    (fun z g _ e => BookJointChoice.bind_mem.mpr ⟨z,g,e⟩) xs m).1 row b
  exact ⟨f,mem,h f hit⟩

theorem common_test (active : ∀ q, t.active (q,()) u = true) (rows : Paragraph → List (Report K V))
    (exactRows : lists refs t u r rows) (ks : List K) (enough : covered rows ks) :
    (∃ o, common refs F S o) ↔ Nonempty (Outcome K V) ∧ search ks (table rows) ≠ [] := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨xs,m,_⟩ := (common_exact refs t u r active rows exactRows ks enough o).mp h
    refine ⟨⟨o⟩,?_⟩
    intro bad
    rw [bad] at m
    cases m
  rintro ⟨⟨fallback⟩,yes⟩
  have live : ∃ xs, xs ∈ search ks (table rows) := by
    cases e : search ks (table rows) with
    | nil => contradiction
    | cons x _ => exact ⟨x,.head _⟩
  obtain ⟨xs,m⟩ := live
  have ok := (sound ks _ enough (table rows)
    (fun z g _ e => BookJointChoice.bind_mem.mpr ⟨z,g,e⟩) xs m).2.2
  exact ⟨_,(common_exact refs t u r active rows exactRows ks enough _).mpr
    ⟨xs,m,merged xs fallback ok⟩⟩

end Obligations.Audit.BookBasis
