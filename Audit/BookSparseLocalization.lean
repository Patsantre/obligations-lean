import Audit.BookSparseClash
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace Revision
variable (rows : I → Entry K V) (required : Question → Prop) (base : Question → Reply)
local notation "Q" => fun i => Entry.ask (rows i)

open BookSuretyPayment Intake Intake.OriginTrace Intake.OriginTrace.Capital

theorem flexible (p : Paragraph) (h : LocalVariants.fixed p ≠ true) :
    p = ⟨.security,4⟩ ∨ p = paragraph .suit ∨ p = ⟨.security,19⟩ ∨ p = ⟨.security,21⟩ := by
  have list : ParagraphReview.paragraphs.filter (fun b => !LocalVariants.fixed b) =
      [⟨.security,4⟩,paragraph .suit,⟨.security,19⟩,⟨.security,21⟩] := rfl
  have m : p ∈ ParagraphReview.paragraphs.filter (fun b => !LocalVariants.fixed b) := List.mem_filter.mpr
    ⟨ParagraphReview.covers p,by cases v : LocalVariants.fixed p <;> simp_all⟩
  rw [list] at m
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using m

def locations (q : Question) :=
  q.q = ⟨.security,4⟩ ∨ q.q = ⟨.security,19⟩ ∨ q.q = ⟨.security,21⟩

variable {T : Type} (ps : I → Fragment K V T sarbash)
  (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
  (rule : PolicyByFacts)

theorem localize (ok : sound base) (h : improved required base ps P B k rule) :
    ∃ g o, Atlas.serves P B k rule g ∧ runs ps g o ∧
      (∀ q, protectedBy P rule q → saved base g q) ∧
      (∀ q, required q → saved base g q) ∧ minimalChange (entries ps) base g ∧
      ∀ q, g q ≠ base q →
        locations q ∧ (∃ ids qs, explanation (entries ps) base g q ids qs) ∧
        ∃ i j, ((entries ps i).ask = q ∨ (entries ps j).ask = q) ∧
          clash (entries ps) base g q i j := by
  obtain ⟨g,o,cert,run,keep,extra,best,reason⟩ := h
  have law : sound g := by obtain ⟨_,_,a,_⟩ := cert; exact a
  have all : ∀ i, agrees (entries ps i) g o := by
    rintro ⟨i,⟨b,hb⟩,j,on⟩
    exact (explain_exact _ _ _ _ hb).mp (run i b hb) j on
  refine ⟨g,o,cert,run,keep,extra,best,?_⟩
  intro q ne
  refine ⟨?_,reason q ne,(direct _ _ _ _ ok law all best).mp ne⟩
  obtain ⟨ids,qs,e⟩ := reason q ne
  rcases flexible q.q e.2.1 with h|h|h
  · exact .inl h
  · exact False.elim (ne (keep q (.inl h)))
  exact .inr h
end Revision
end Obligations.Audit.BookFill.Sparse
