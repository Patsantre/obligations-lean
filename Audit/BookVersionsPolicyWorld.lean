import Audit.BookVersionsPolicyOpen
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

variable (src : I → Source P r)
local notation "DS" => Sales.Timed.revised (books (original src)) (correction src)
local notation "B" => expanded DS
local notation "M" => family DS everywhere
local notation "Plans" => fun i => planOf (expanded DS i)

def certifiedBy (f : Question → Reply) :=
  ∃ y : Portfolio.Answers Plans, explainsAll DS f y ∧
  ∀ a, (M).admissible a → Witness M a y ∧
    ∀ i : Version (Copy src) P, ∀ q : Paragraph,
      Sales.Timed.accepted (query ((B) i) (a.history i) q)
        (f (query ((B) i) (a.history i) q)) ∧
      ((∃ c, (M).gap a ⟨i,⟨(q,()),c⟩⟩) ↔
        Universal.hasGap (query ((B) i) (a.history i) q))

theorem certify {rule : PolicyByFacts} {f : Question → Reply}
    (law : servesPolicy P r rule f) (h : ∀ i, reflects (src i) (byFacts rule)) :
    certifiedBy src f := by
  let reg : Register P := byFacts rule
  have ok (i : Copy src) : reflects (original src i) reg := h i.1
  let y := results reg (original src) (correction src) ok
  have e : explainsAll DS f y :=
    fun i q => law.2 (original src i.1) (correction src i.1) (ok i.1) i.2 q
  refine ⟨y,e,?_⟩
  intro a valid
  have hist : a.history = Prod.snd := valid.2
  obtain ⟨w,ans⟩ := resolve reg (original src) (correction src) ok a valid
  refine ⟨⟨⟨w.1.1,?_⟩,w.2⟩,?_⟩
  · intro i j q _ eq
    rw [hist] at eq
    exact (e i q).symm.trans ((congrArg f eq).trans (e j q))
  intro i q
  refine ⟨?_,(ans i q).2⟩
  have accept := (ans i q).1
  rw [hist] at accept ⊢
  change Sales.Timed.accepted (query ((B) i) i.2 q) (f (query ((B) i) i.2 q))
  rw [e i q]
  exact accept

theorem certified_exact : oneLaw src ↔ ∃ f, sound f ∧ certifiedBy src f  := by
  constructor
  · rintro ⟨f,y,h,e,w⟩
    exact ⟨f,h,y,e,w⟩
  rintro ⟨f,h,y,e,w⟩
  exact ⟨f,y,h,e,w⟩

end Obligations.Audit.BookFill.Versions
