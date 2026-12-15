import Audit.BookVersionsWitness
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Events Sales.Timed Paragraphs BookSuretyPayment
variable (s : Source P r)
variable (reg : Register P) (src : I → Source P r)
  (changes : ∀ i, Revision (books src i)) (hs : ∀ i, reflects (src i) reg)
local notation "DS" => Sales.Timed.revised (books src) changes
local notation "B" => expanded DS
local notation "M" => family DS (ties src)
local notation "A" => fun i => planOf (expanded DS i)

def resolved (reg : Register P) (agree : ∀ i, reflects (src i) reg) :=
  ∀ u, (M).admissible u →
    Witness M u (results reg src changes agree) ∧
    ∀ v : Version I P, ∀ q : Paragraph,
      Sales.Timed.accepted (query ((B) v) (u.history v) q)
        (reply ((B) v) (results reg src changes agree v) q) ∧
      ((∃ c, (M).gap u ⟨v,⟨(q,()),c⟩⟩) ↔ Universal.hasGap (query ((B) v) (u.history v) q))

theorem resolve (agree : ∀ i, reflects (src i) reg) :
    resolved src changes reg agree := by
  intro u h
  refine ⟨witness reg src changes agree u h,?_⟩
  intro v q
  constructor
  · rw [show u.history = Prod.snd from h.2]
    exact complete _ reg (changes v.1) (agree v.1) v.2 q
  let d := (B) v
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q
    (stamp d.cut d.day (u.history v))
  exact ⟨fun ⟨c,x⟩ => ⟨c,x.2⟩,fun ⟨c,x⟩ => ⟨c,on,x⟩⟩

theorem global105 :
    (∃ (reg : Register P) (agree : ∀ i, reflects (src i) reg),
      ∀ changes : ∀ i, Revision (books src i), resolved src changes reg agree) ↔
      penalties src ∧ sameParts src := by
  rw [← sources105,register_exact]
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨g,h⟩
  rintro ⟨g,h⟩
  exact ⟨g,h,fun c => resolve g src c h⟩

end Obligations.Audit.BookFill.Versions
