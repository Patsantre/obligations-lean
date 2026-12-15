import Audit.BookBatchSheet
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

theorem shared_answers (ord : b ≤ a) (fixed : staticRows s) (good : G) :
    ∃ y : Nat → Z, (∀ xs n, (B) xs n → Witness M ((A) xs) (y n)) ∧
      (∀ m n k, k ≠ .inl .surviving → (y m).1 k = (y n).1 k) ∧
      (∀ m n i, index R i ≠ U → (y m).2 i = (y n).2 i) := by
  let _ : DecidableEq (Slot R) := Classical.typeDecidableEq _
  obtain ⟨o,base,extend⟩ := shared_sheet p out a b other cut day amount terms r s ord fixed good
  have all := every_slot p out a b other cut day amount terms r s
  let pick := fun k => Classical.choose (base k (all [] k))
  let reply := fun (n : Nat) (k : Slot R) =>
    if h : U = k then (h ▸ (show Answer R F U from n) : Answer R F k) else pick k
  refine ⟨fun n => (setSurviving o n,fun i => some (reply n (index R i))),?_,?_,?_⟩
  · intro xs n bounds
    have test (k) : explains R F ((A) xs) (setSurviving o n) k (reply n k) := by
      simp only [reply]
      split
      · next h =>
          subst k
          obtain ⟨x,hx⟩ := extend xs n bounds U (all xs U)
          have eq := suit_value p out a b other cut day amount terms r s xs _ x hx
          have e : (show Answer R F U from n) = x := Option.some.inj eq
          rw [← e] at hx
          exact hx
      · next h =>
          exact move_explanation p out a b other cut day amount terms r s fixed o n [] xs k
            (Ne.symm h) (pick k) (Classical.choose_spec (base k (all [] k)))
    have w := RegistryIdentity.assemble R F (domain (histories cut day) r) ((A) xs)
      (setSurviving o n) (fun k => some (reply n k)) (fun k _ => ⟨_,rfl,test k⟩)
    have on (i) : (F).active i ((A) xs) = true := by
      obtain ⟨j,⟨⟩⟩ := i
      exact active p out a b other cut day amount terms s j (stamp cut day xs)
    simp only [on, if_true] at w
    exact w
  · rintro m n (k|k) h
    · cases k <;> first | rfl | contradiction
    rfl
  intro m n i h
  simp only [reply,dif_neg (Ne.symm h)]

end Obligations.Audit.BookFill
