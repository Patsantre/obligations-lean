import Audit.BookBatchAnswers
import Audit.BookBatchIntervals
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
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
local notation "M" => registry R (BookColumns.plan R W) (domain (histories cut day) r)
local notation "Z" => RegistryIdentity.Result R F

variable {I : Type} (files : I → Lawsuits Id Party) (edge : I → I → Prop)

def linkedResults :=
  ∃ y : I → Z, (∀ i, Witness M ((A) (files i)) (y i)) ∧
    (∀ i j, edge i j → y i = y j) ∧
    (∀ i j k, k ≠ .inl .surviving → (y i).1 k = (y j).1 k) ∧
    (∀ i j k, index R k ≠ U → (y i).2 k = (y j).2 k)

theorem linked_exact (ord : b ≤ a) (fixed : staticRows s) (good : G) :
    linkedResults p out a b other cut day amount terms r s files edge ↔
      overlaps edge (fun i => lo amount (summaryOf out cut day (files i)))
        (fun i => hi amount (summaryOf out cut day (files i))) := by
  rw [← intervals_exact]
  constructor
  · rintro ⟨y,w,same,_⟩
    have test (i) := sheet_bounds p out a b other cut day amount terms r s ord (files i) _
      (RegistryIdentity.extract R F _ _ (y i) (w i))
    let n := fun i => Classical.choose (test i)
    have value (i) : (y i).1 (.inl .surviving) = some (n i) :=
      (Classical.choose_spec (test i)).1
    refine ⟨n,fun i => (Classical.choose_spec (test i)).2,?_⟩
    intro i j h
    apply Option.some.inj
    rw [← value i,← value j,same i j h]
  rintro ⟨n,bounds,same⟩
  obtain ⟨y,w,fields,answers⟩ := shared_answers p out a b other cut day amount terms r s ord fixed good
  exact ⟨fun i => y (n i),fun i => w _ _ (bounds i),fun i j h => congrArg y (same i j h),
    fun _ _ => fields _ _,fun _ _ => answers _ _⟩

end Obligations.Audit.BookFill
