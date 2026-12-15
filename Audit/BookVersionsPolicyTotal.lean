import Audit.BookVersionsPolicyAnswer
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

private theorem extend_large {I : Type 1} (ask : I → Question) (give : I → Reply)
    (same : ∀ i j, ask i = ask j → give i = give j)
    (ok : ∀ i, Sales.Timed.accepted (ask i) (give i)) :
    ∃ f, sound f ∧ ∀ i, f (ask i) = give i := by
  letI : ∀ b, Decidable (∃ i, ask i = b) := fun _ => Classical.propDecidable _
  let f := fun b => if h : ∃ i, ask i = b then give h.choose else Identity.answer b
  refine ⟨f,?_,?_⟩
  · intro b valid
    dsimp only [f]
    split
    · next h => exact (congrArg (fun z => Sales.Timed.accepted z (give h.choose)) h.choose_spec).mp (ok h.choose)
    exact standard_sound b valid
  intro i
  have h : ∃ j, ask j = ask i := ⟨i,rfl⟩
  simp only [f,dif_pos h]
  exact same _ _ h.choose_spec


structure Occurrence (P : Type) [DecidableEq P] (r : Profile) (rule : PolicyByFacts) where
  s : Source P r
  c : Revision s.book
  h : reflects s (byFacts rule)
  xs : Lawsuits String P
  q : Paragraph

def servesPolicy (P : Type) [DecidableEq P] (r : Profile) (rule : PolicyByFacts)
    (f : Question → Reply) :=
  sound f ∧ ∀ (s : Source P r) (c : Revision s.book) (h : reflects s (byFacts rule))
    (xs : Lawsuits String P) (q : Paragraph),
    f (query (revise s.book c) xs q) =
      reply (revise s.book c) (answer s (byFacts rule) c h xs) q

theorem total_policy (P : Type) [DecidableEq P] (r : Profile) (rule : PolicyByFacts) :
    ∃ f, servesPolicy P r rule f := by
  obtain ⟨f,h,e⟩ := extend_large
    (fun o : Occurrence P r rule => query (revise o.s.book o.c) o.xs o.q)
    (fun o => reply (revise o.s.book o.c) (answer o.s (byFacts rule) o.c o.h o.xs) o.q)
    (fun a b => same_reply rule a.s b.s a.c b.c a.h b.h a.xs b.xs a.q b.q)
    (fun a => complete a.s (byFacts rule) a.c a.h a.xs a.q)
  exact ⟨f,h,fun s c ok xs q => e ⟨s,c,ok,xs,q⟩⟩

end Obligations.Audit.BookFill.Versions
