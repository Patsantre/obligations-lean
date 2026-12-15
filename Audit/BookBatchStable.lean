import Audit.BookFillFinalProof
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}

def staticItem {j : Paragraph} (a : Item Id Party V j) :=
  (∀ x y, a.src.facts x = a.src.facts y) ∧
  ∀ v, a.src.report v (.inl .surviving) = none

def staticRows {want : Paragraph → Prop} (rows : Supply Id Party V want) :=
  ∀ j h, staticItem (rows j h)

theorem static_add {want : Paragraph → Prop} {n : Paragraph} {a : Item Id Party V n}
    {s : Supply Id Party V (exceptFor want n)} (one : staticItem a) (rest : staticRows s) :
    staticRows (add (need := want) n a s) := by
  intro j h
  unfold add
  split
  · next eq => subst j; exact one
  exact rest _ _

theorem static_group {want : Paragraph → Prop} {K : Type} {root : K → Paragraph}
    {items : ∀ k, Item Id Party V (root k)} {s : Supply Id Party V (outside want root)}
    (one : ∀ k, staticItem (items k)) (rest : staticRows s) :
    staticRows (insertGroup (need := want) root items s) := by
  intro j h
  unfold insertGroup
  split
  · next hit =>
      have transport (k : K) (eq : root k = j) :
          staticItem (eq ▸ items k : Item Id Party V j) := by subst j; exact one k
      exact transport _ (Classical.choose_spec hit)
  exact rest _ _

def setSurviving (o : Full V) (n : Nat) : Full V
  | .inl .surviving => some n
  | k => o k

theorem static_move {want : Paragraph → Prop} {rows : Supply Id Party V want}
    (stable : staticRows rows) (t : Terms) (xs ys : Lawsuits Id Party) (r : Profile)
    (o : Full V) (n : Nat) (ok : allFit t xs r rows o) :
    allFit t ys r rows (setSurviving o n) := by
  intro j h root
  obtain ⟨x,w,hit⟩ := ok j h root
  obtain ⟨facts,quiet⟩ := stable j h
  refine ⟨x,?_,?_⟩
  · unfold input
    rw [facts ys xs]
    exact w
  rintro (k | k) v eq
  · cases k <;> first | exact hit _ _ eq | rw [quiet] at eq; contradiction
  exact hit _ _ eq

end Obligations.Audit.BookFill
