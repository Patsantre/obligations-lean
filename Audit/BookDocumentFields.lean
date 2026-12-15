import Audit.BookReplayTests
namespace Obligations.Audit.BookFill.Documents
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}


def isolatedItem {j : Paragraph} (a : Item Id Party (bankFields Id Party V) j) :=
  (¬ ∃ i, bankRoot i = j) → ∀ v k, a.src.report v (freeColumn (.inl k)) = none

def isolatedRows {want : Paragraph → Prop} (rows : Supply Id Party (bankFields Id Party V) want) :=
  ∀ j h, isolatedItem (rows j h)

theorem isolated_add {want : Paragraph → Prop} {n : Paragraph} {a : Item Id Party (bankFields Id Party V) n}
    {s : Supply Id Party (bankFields Id Party V) (exceptFor want n)} (one : isolatedItem a) (rest : isolatedRows s) :
    isolatedRows (add (need := want) n a s) := by
  intro j h
  unfold add
  split
  · next eq => subst j; exact one
  exact rest _ _

theorem isolated_group {want : Paragraph → Prop} {K : Type} {root : K → Paragraph}
    {items : ∀ k, Item Id Party (bankFields Id Party V) (root k)} {s : Supply Id Party (bankFields Id Party V) (outside want root)}
    (one : ∀ k, isolatedItem (items k)) (rest : isolatedRows s) :
    isolatedRows (insertGroup (need := want) root items s) := by
  intro j h
  unfold insertGroup
  split
  · next hit =>
      have transport (k : K) (eq : root k = j) :
          isolatedItem (eq ▸ items k : Item Id Party (bankFields Id Party V) j) := by subst j; exact one k
      exact transport _ (Classical.choose_spec hit)
  exact rest _ _


def update (o : Full (bankFields Id Party V)) (y : BookBankGap.Field → Int) : Full (bankFields Id Party V)
  | .inr (some (.inr (some (some (some (some (.inr (.inr (.inl k))))))))) => y k
  | k => o k

theorem unchanged {j : Paragraph} (a : Item Id Party (bankFields Id Party V) j)
    (quiet : isolatedItem a) (off : ¬ ∃ i, bankRoot i = j)
    (t : Terms) (xs : Lawsuits Id Party) (r : Profile) (o : Full (bankFields Id Party V))
    (y : BookBankGap.Field → Int) (ok : fits a t xs r o) : fits a t xs r (update o y) := by
  obtain ⟨v,w,hit⟩ := ok
  refine ⟨v,w,?_⟩
  rintro (k | (_ | (l | (_ | (_ | (_ | (_ | (m | (n | (f | z)))))))))) u eq
  all_goals first | exact hit _ _ eq | exact False.elim (Option.noConfusion ((quiet off v _).symm.trans eq))

end Obligations.Audit.BookFill.Documents
