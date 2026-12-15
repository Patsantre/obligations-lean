import Audit.BookVersionsOracle
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

open RegistryIdentity

def sound (f : Question → Reply) :=
  ∀ b : Question, (instanceAt b.q b.args).model.admissible b.facts →
    Sales.Timed.accepted b (f b)

theorem standard_sound : sound Identity.answer := by
  intro b ok
  have h : ∃ x, Witness (instanceAt b.q b.args).model b.facts x := (instanceAt b.q b.args).registered.realizable (entry b.q).proved b.facts ok
  exact ⟨_,h.choose_spec,by simp only [Identity.answer,standard,dif_pos h]⟩

theorem extend_rule (ask : I → Question) (give : I → Reply)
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

variable (ds : I → Identity.Case String P r)
local notation "B" => expanded ds
local notation "M" => family ds everywhere
local notation "Plans" => fun i => planOf (expanded ds i)

local notation "U" => point (I := I) (P := P) (r := r)

def explainsAll (f : Question → Reply) (y : Portfolio.Answers Plans) :=
  ∀ i : Version I P, ∀ q : Paragraph, f (query ((B) i) i.2 q) = reply ((B) i) (y i) q

theorem single_rule (y : Portfolio.Answers Plans) (w : Witness M U y) :
    ∃ f, sound f ∧ explainsAll ds f y := by
  have base : Witness (Portfolio.combined Plans (commonFields ds) (fun h => h = Prod.snd)) U y :=
    ⟨w.1.1.1,w.2⟩
  have localW := ((Portfolio.witness_iff ..).mp base).2
  obtain ⟨f,h,e⟩ := extend_rule
    (fun p : Version I P × Paragraph => query ((B) p.1) p.1.2 p.2)
    (fun p => reply ((B) p.1) (y p.1) p.2)
    (fun a b => agree_questions ds y w a.1 b.1 a.2 b.2)
    (fun p => Sales.Timed.answers _ _ _ (localW p.1) p.2)
  exact ⟨f,h,fun i q => e (i,q)⟩

end Obligations.Audit.BookFill.Versions
