import Audit.BookReplayThree
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

private theorem filing_inj (a b : Assessment SuretyConsistency.FilingBounds Unit)
    (same : (⟨paragraph .suit,PUnit.unit,a⟩ : Question) = ⟨paragraph .suit,PUnit.unit,b⟩) :
    a = b := by
  injection same

theorem same_lower (e : Case Id Party r) (xs ys : Lawsuits Id Party)
    (eq : query d xs (paragraph .suit) = query e ys (paragraph .suit)) :
    (planOf d).low xs .surviving = (planOf e).low ys .surviving := by
  have same := filing_inj (docket d.out d.cut d.day d.amount xs)
    (docket e.out e.cut e.day e.amount ys) eq
  exact congrArg (fun a => min a.history.collectible a.history.lower) same

def pool (k : Topic) : List (AnswerType k) := by
  let i := index R (topic k,())
  have choices := LocalVariants.candidates (number R i) ((F).args i) (inputs R F ((A) []) i)
  dsimp only [i] at choices
  cases k <;> exact choices

theorem in_pool (y : (planOf d).Result) (base : runAt d [] y) (k : Topic) :
    ∃ v ∈ pool d k, triple d y k = some v := by
  let q := topic k
  have on := active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day [])
  obtain ⟨x,hit,wx,_⟩ := RegistryModel.projection (row R F) (domain (histories d.cut d.day) r) ((A) []) y
    ((RegistryIdentity.witness R F _ _ y).mp base.1).1 (q,()) on
  let i := index R (q,())
  have bad : LocalVariants.fixed (number R i) ≠ true := by
    cases k <;> exact Bool.false_ne_true
  have ok := LocalVariants.variable_cases (number R i) bad ((F).args i) (inputs R F ((A) []) i) x wx
  cases k <;> exact ⟨x,ok,hit⟩

end Obligations.Audit.BookFill.Identity
