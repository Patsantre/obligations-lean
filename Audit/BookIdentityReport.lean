import Audit.BookIdentityAligned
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

theorem reported (xs : Lawsuits Id Party) (y : (planOf d).Result)
    (w : Witness (planOf d).model ((planOf d).view xs) y) (q : Paragraph) :
    ∃ x, y.2 (q,()) = some x ∧ ParagraphFields.extendsReport y.1 ((F).write (q,()) x) := by
  obtain ⟨x,e,_,fit⟩ := RegistryModel.projection (row R F) (domain (histories d.cut d.day) r) ((A) xs) y
    ((RegistryIdentity.witness R F _ _ y).mp w).1 (q,())
    (active d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows q (stamp d.cut d.day xs))
  exact ⟨x,e,fit⟩

theorem suit_reply (xs : Lawsuits Id Party) (y : (planOf d).Result)
    (w : Witness (planOf d).model ((planOf d).view xs) y) :
    reply d y (paragraph .suit) =
      ⟨paragraph .suit,PUnit.unit,(planOf d).ledger y .surviving⟩ := by
  obtain ⟨x,e,fit⟩ := reported d xs y w (paragraph .suit)
  have value : (planOf d).ledger y .surviving = some (show Nat from x) :=
    fit (.inl .surviving) _ rfl
  unfold reply
  simp only [e,value]
  rfl

variable (cases : I → Case Id Party r)
theorem shared_suit {a} {y}
    (w : Witness (unified cases (links cases) (consistentFacts cases)) a y)
    (i j : I) (same : sameSnapshot (cases i) (cases j)) :
    reply (cases i) (y i) (paragraph .suit) = reply (cases j) (y j) (paragraph .suit) := by
  have base : Witness (Portfolio.combined (fun t => planOf (cases t)) (links cases) (consistentFacts cases)) a y :=
    ⟨w.1.1,w.2⟩
  obtain ⟨agree,all⟩ := (Portfolio.witness_iff ..).mp base
  rw [suit_reply _ _ _ (all i),suit_reply _ _ _ (all j)]
  have eq := agree (i,.surviving) (j,.surviving) ⟨rfl,same⟩
  exact congrArg (fun x => (⟨paragraph .suit,PUnit.unit,x⟩ : Reply)) eq

end Obligations.Audit.BookFill.Identity
