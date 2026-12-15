import Audit.BookVersionsRule
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment

variable (ds : I → Identity.Case String P r)
local notation "B" => expanded ds
local notation "M" => family ds everywhere
local notation "Plans" => fun i => planOf (expanded ds i)

local notation "U" => point (I := I) (P := P) (r := r)

def uniform105 := ∃ f : Question → Reply, ∃ y : Portfolio.Answers Plans,
  sound f ∧ explainsAll ds f y ∧
  ∀ a, (M).admissible a → Witness M a y ∧
    ∀ i : Version I P, ∀ q : Paragraph,
      Sales.Timed.accepted (query ((B) i) (a.history i) q)
        (f (query ((B) i) (a.history i) q)) ∧
      ((∃ c, (M).gap a ⟨i,⟨(q,()),c⟩⟩) ↔
        Universal.hasGap (query ((B) i) (a.history i) q))

theorem uniform_exact : uniform105 ds ↔ baseline ds everywhere := by
  rw [← family_exact]
  constructor
  · rintro ⟨_,y,_,_,w⟩ a valid
    exact ⟨y,(w a valid).1⟩
  intro joint
  obtain ⟨y,w⟩ := joint U ⟨rfl,rfl⟩
  obtain ⟨f,h,e⟩ := single_rule ds y w
  refine ⟨f,y,h,e,?_⟩
  rintro ⟨hist,cut,known,reading⟩ ⟨_,eq⟩
  change hist = Prod.snd at eq
  subst hist
  refine ⟨w,?_⟩
  intro i q
  constructor
  · change Sales.Timed.accepted (query ((B) i) i.2 q) (f (query ((B) i) i.2 q))
    rw [e i q]
    have base : Witness (Portfolio.combined Plans (commonFields ds) (fun u => u = Prod.snd)) U y :=
      ⟨w.1.1.1,w.2⟩
    exact Sales.Timed.answers _ _ _ (((Portfolio.witness_iff ..).mp base).2 i) q
  let d := (B) i
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q
    (stamp d.cut d.day i.2)
  exact ⟨fun ⟨c,x⟩ => ⟨c,x.2⟩,fun ⟨c,x⟩ => ⟨c,on,x⟩⟩

theorem uniform_check [DecidableEq I] (docs : I → Inputs)
    (link : I → I → Topic → Bool) (ids : List I) (cover : ∀ i, i ∈ ids)
    (des : ∀ i, Describes (ds i) (docs i))
    (eq : ∀ i j k, link i j k = true ↔ query (ds i) [] (topic k) = query (ds j) [] (topic k)) :
    uniform105 ds ↔ check docs link ids = true := by
  have conn : (fun i j k => link i j k = true) = linkedTopic ds everywhere := by
    funext i j k
    exact propext ((eq i j k).trans (and_iff_right trivial).symm)
  rw [uniform_exact,choices docs ds everywhere des,check_exact _ _ ids cover,conn]

end Obligations.Audit.BookFill.Versions
