import Audit.BookClaimRevision
import Audit.BookDocumentRows
namespace Obligations.Audit.BookClaimFrame
open BookFill BookSuretyPayment Paragraphs RegistryIdentity BookReadings
open BookChronology hiding Field
open BookBankGap (Field)
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

variable {Id Party X : Type} {V : X → Type}


variable (o : Full (bankFields Id Party V)) (y : Field → Int)

abbrev setBank := Documents.update o y

theorem get : bankAt (setBank o y) = y := rfl

theorem other (j : (Columns (Field ⊕ X))) (off : ∀ i, freeColumn (.inl i) ≠ j) :
    setBank o y j = o j := by
  rcases j with (i | (_ | (l | (_ | (_ | (_ | (_ | (b | (c | (k | z))))))))))
  all_goals first | rfl | exact False.elim (off k rfl)

theorem restore : setBank o (bankAt o) = o := by
  funext j
  rcases j with (i | (_ | (l | (_ | (_ | (_ | (_ | (b | (c | (k | z)))))))))) <;> rfl

theorem twice (w : Field → Int) : setBank (setBank o y) w = setBank o w := by
  funext j
  rcases j with (i | (_ | (l | (_ | (_ | (_ | (_ | (b | (c | (k | z)))))))))) <;> rfl

theorem commute (n : Nat) :
    setBank (setSurviving o n) y = setSurviving (setBank o y) n := by
  funext j
  rcases j with (i | (_ | (l | (_ | (_ | (_ | (_ | (b | (c | (k | z))))))))))
  all_goals first | rfl | (cases i <;> rfl)

variable {need : Paragraph → Prop}
def outsideBank (a b : Supply Id Party (bankFields Id Party V) need) :=
  ∀ j h, (¬ ∃ i, bankRoot i = j) → a j h = b j h

theorem one {q : Paragraph} {i : Item Id Party (bankFields Id Party V) q}
    {a b : Supply Id Party (bankFields Id Party V) (exceptFor need q)}
    (rest : outsideBank a b) :
    outsideBank (add (need := need) q i a) (add q i b) := by
  intro j h off
  unfold add
  split
  · rfl
  exact rest _ _ off

theorem group {K : Type} {key : K → Paragraph} {items : ∀ k, Item Id Party (bankFields Id Party V) (key k)}
    {a b : Supply Id Party (bankFields Id Party V) (outside need key)}
    (rest : outsideBank a b) :
    outsideBank (insertGroup (need := need) key items a) (insertGroup key items b) := by
  intro j h off
  unfold insertGroup
  split
  · rfl
  exact rest _ _ off

def frozen (j : Columns (Field ⊕ X)) :=
  j ≠ freeColumn (.inl .bank) ∧ j ≠ freeColumn (.inl .principal)

def sameOutside (p : Full (bankFields Id Party V)) :=
  ∀ j, frozen j → p j = o j

theorem fixed (quiet : ∀ i, i ≠ .bank → i ≠ .principal → y i = bankAt o i) :
    sameOutside o (setBank o y) := by
  intro j q
  by_cases hit : ∃ i, freeColumn (.inl i) = j
  · obtain ⟨i,rfl⟩ := hit
    exact quiet i (fun eq => q.1 (by rw [eq])) (fun eq => q.2 (by rw [eq]))
  exact other o y j (fun i e => hit ⟨i,e⟩)

theorem only (p : Full (bankFields Id Party V)) (eq : bankAt p = y)
    (ok : sameOutside o p) : p = setBank o y := by
  funext j
  by_cases hit : ∃ i, freeColumn (.inl i) = j
  · obtain ⟨i,rfl⟩ := hit
    exact congrFun eq i
  have no : ∀ i, freeColumn (.inl i) ≠ j := fun i e => hit ⟨i,e⟩
  exact (ok j ⟨(no .bank).symm,(no .principal).symm⟩).trans (other o y j no).symm

theorem back (p : Full (bankFields Id Party V)) (h : p = setBank o y) :
    setBank p (bankAt o) = o := by rw [h,twice,restore]

theorem quietSurviving (n : Nat) : bankAt (setSurviving o n) = bankAt o := rfl

end Obligations.Audit.BookClaimFrame
