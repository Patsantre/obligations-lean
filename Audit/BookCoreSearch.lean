import Audit.BookCoreReduce
namespace Obligations.Audit.BookCore
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open BookBasis
local instance chapterEq : DecidableEq Chapter := by
  intro c d
  cases c <;> cases d <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)
scoped instance paragraphEq : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  if same : c = d then
    subst d
    if num : i = j then
      subst j; exact isTrue rfl
    else
      exact isFalse (by intro eq; cases eq; exact num rfl)
  else exact isFalse (by intro eq; cases eq; exact same rfl)

variable {K : Type} {V : K → Type} [∀ k, DecidableEq (V k)]
  (ks : List K) (data : Paragraph → List (Report K V))

def fits (qs : List Paragraph) :=
  ∃ o : Outcome K V, ∀ q ∈ qs, ∃ f ∈ data q, extendsReport o f

def testRows (qs : List Paragraph) := !(search ks (qs.map data)).isEmpty

theorem test_exact (full : Nonempty (Outcome K V)) (enough : covered data ks)
    (qs : List Paragraph) : testRows ks data qs = true ↔ fits data qs := by
  have sub : ∀ row ∈ qs.map data, ∀ f ∈ row, f ∈ (table data).bind id := by
    intro row m f b
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
    exact BookJointChoice.bind_mem.mpr ⟨data q,List.mem_map.mpr ⟨q,ParagraphReview.covers _,rfl⟩,b⟩
  constructor
  · intro yes
    obtain ⟨fallback⟩ := full
    have live : ∃ xs, xs ∈ search ks (qs.map data) := by
      cases e : search ks (qs.map data) with
      | nil => simp [testRows,e,List.isEmpty] at yes
      | cons x _ => exact ⟨x,.head _⟩
    obtain ⟨xs,m⟩ := live
    have good := BookBasis.sound ks _ enough _ sub xs m
    refine ⟨combineRows xs fallback,?_⟩
    intro q b
    obtain ⟨f,h,z⟩ := good.1 (data q) (List.mem_map.mpr ⟨q,b,rfl⟩)
    exact ⟨f,h,merged xs fallback good.2.2 f z⟩
  · rintro ⟨o,h⟩
    have ok : ∀ row ∈ qs.map data, ∃ f ∈ row, extendsReport o f := by
      intro row m
      obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
      exact h q b
    obtain ⟨xs,m,_⟩ := complete ks _ o ok
    cases e : search ks (qs.map data) with
    | nil => rw [e] at m; cases m
    | cons => simp [testRows,e,List.isEmpty]

def locate := diagnose (testRows ks data) ParagraphReview.paragraphs

theorem located (full : Nonempty (Outcome K V)) (enough : covered data ks) :
    (locate ks data = none ↔ fits data ParagraphReview.paragraphs) ∧
    ∀ ys, locate ks data = some ys → irreducible (fits data) ys := by
  apply diagnosis _ _ (test_exact ks data full enough)
  rintro xs ys sub ⟨o,h⟩
  exact ⟨o,fun x m => h x (sub x m)⟩

end Obligations.Audit.BookCore
