import Audit.BookBatchStable
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
  (terms : Terms) (r : Profile) (s : Supply Id Party V missing)
local notation "D" => rest terms s
local notation "R" => refsAt (location p cut day D)
local notation "W" => whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "A" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 1500000

theorem source_stable (fixed : staticRows s) (slot : Slot R) (off : slot ≠ U) :
    (∀ x y, (F).facts slot x = (F).facts slot y) ∧
    ∀ v, ((W).source slot).report v (.inl .surviving) = none := by
  obtain ⟨_,⟨j,⟨⟩⟩,eq⟩ := slot
  subst_vars
  change index R (j,()) ≠ U at off
  change staticItem (installed p out a b other cut day amount terms s j)
  cases eq : selectTag j with
  | none =>
    rw [lookup p out a b other cut day amount terms s j eq]
    exact fixed _ _
  | some tag =>
    rw [← selected j tag eq] at off
    rw [← selected j tag eq]
    cases tag <;> first | exact ⟨fun _ _ => rfl,fun _ => rfl⟩ | exact False.elim (off rfl)

theorem every_slot (xs : Lawsuits Id Party) (k : Slot R) : used R F ((A) xs) k := by
  obtain ⟨_,i,h⟩ := k
  subst_vars
  exact ⟨i,rfl,active p out a b other cut day amount terms s i.1 _⟩

theorem move_explanation (fixed : staticRows s) (o : Full V) (n : Nat)
    (xs ys : Lawsuits Id Party) (slot : Slot R) (off : slot ≠ U)
    (v : Answer R F slot) (ok : explains R F ((A) xs) o slot v) :
    explains R F ((A) ys) (setSurviving o n) slot v := by
  obtain ⟨facts,quiet⟩ := source_stable p out a b other cut day amount terms s fixed slot off
  have eq : inputs R F ((A) ys) slot = inputs R F ((A) xs) slot := by
    unfold inputs
    rw [facts _ xs]
    rfl
  refine ⟨eq.symm ▸ ok.1,?_⟩
  rintro ⟨j,⟨⟩⟩ h _on
  subst slot
  have old := ok.2 (j,()) rfl (active p out a b other cut day amount terms s j _)
  rintro (k | k) w hit
  · cases k <;> first | exact old _ _ hit | exact False.elim (Option.noConfusion ((quiet v).symm.trans hit))
  exact old _ _ hit

theorem suit_value (xs : Lawsuits Id Party) (o : Full V) (v : Answer R F U)
    (ok : explains R F ((A) xs) o U v) :
    o (.inl .surviving) = some (show Nat from v) :=
  by exact ok.2 (paragraph Tag.suit,()) rfl (active p out a b other cut day amount terms s (paragraph Tag.suit) (stamp cut day xs)) (.inl .surviving) _ rfl

end Obligations.Audit.BookFill
