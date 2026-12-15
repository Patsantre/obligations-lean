import Audit.BookVersionsAnchorBuild
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

variable (src : I → Source P r) (fixed : I → Prop)

variable (next : I → Source P r)

theorem law_frame (h : ∀ i, Preserved (src i) (next i)) :
    oneLaw next ↔
      (∀ i j, courtFacts (src i) = courtFacts (src j) →
        (next i).penalty = (next j).penalty) ∧ sharesAgree src := by
  have ref (i) : courtFacts (next i) = courtFacts (src i) := congrArg Prod.snd (h i).ref
  have key (i) : bankFacts next i = bankFacts src i := congrArg Prod.snd (bank_frame (h i))
  have f (i) : fee (next i) = fee (src i) := congrArg (fun b => b.award.grossLiability) (h i).bank
  have d (i) := (h i).observed
  rw [law_exact]
  change ((∀ i j, courtFacts (next i) = courtFacts (next j) →
    (next i).penalty = (next j).penalty) ∧ sharesAgree next) ↔ _
  simp only [sharesAgree,key,f,d,ref]

theorem must_agree (h : settlement src fixed next) (law : oneLaw next) :
    bindingAgree src fixed ∧ sharesAgree src := by
  obtain ⟨court,part⟩ := (law_frame src next h.1).mp law
  have keep (i) (b : binding src fixed i) : next i = src i :=
    b.elim (h.2.1 i) (respect_filed src fixed h i)
  refine ⟨?_,part⟩
  intro i j e a b
  have eq := court i j e
  rw [keep i a,keep j b] at eq
  exact eq

end Obligations.Audit.BookFill.Versions
