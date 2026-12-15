import Audit.BookEnumerateArchive
namespace Obligations.Audit.BookEnumerate
open BookFill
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
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 380000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)

open ParagraphFields
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Rows" => Paragraph → List (Report (BookSuretyPayment.Key ⊕ X) (Value V))

open BookBasis
variable (eqV : Equality V) (ks : List (BookSuretyPayment.Key ⊕ X)) (seed : Paragraph → Report (BookSuretyPayment.Key ⊕ X) (Value V))
local notation "Generated" => build R W B₀ r seed

theorem root_slot (q : Paragraph) :
    index R (q,()) = index R (leader q,()) := by
  have canon := canonical _ (leader_root q)
  have loc : location p cut day D q () = location p cut day D (leader q) () := by
    unfold location
    rw [no_extra_alias]
    cases e : selectTag q with
    | some i => rfl
    | none =>
      have eq : selectTag (leader q) = none := (no_extra_alias q).trans e
      simp only [rest,e,eq]
      have same (a b : Paragraph) (h : a = b) (ha : missing a) (hb : missing b) :
          (s a ha).cut = (s b hb).cut ∧ (s a ha).known = (s b hb).known := by
        subst b
        exact ⟨rfl,rfl⟩
      have x := same _ _ canon.symm (alias q e) (alias _ eq)
      split <;> split <;> simp [x.1,x.2]
      · rename_i _ _ hit
        rw [eq] at hit
        contradiction
      · rename_i _ hit _
        rw [e] at hit
        contradiction
  apply (RegistryIdentity.same_iff ..).mpr
  exact ⟨canon.symm,rfl,rfl,congrArg Address.cut loc,congrArg Address.known loc⟩

def rootsNeeded := roots.filter fun q => !(flexible q)

theorem count : rootsNeeded.length = 78 := rfl

def supplied :=
  ∀ q ∈ rootsNeeded, issued R W B₀ r q (seed q)

theorem fromRoots (h : supplied p out a b other cut day amount terms r s seed) :
    certified R W B₀ r (fun q => seed (leader q)) := by
  intro q pin
  have ok := h (leader q) (List.mem_filter.mpr ⟨leader_root q,by
    change flexible (leader q) = false at pin
    simp [pin]⟩)
  let emits := fun (i : Slot R) => ∃ x, Witness (localAt R F i).model
    (inputs R F ((AtD) []) i) x ∧ ((W).source i).report x = seed (leader q)
  change emits (index R (q,()))
  rw [root_slot]
  exact ok

end Obligations.Audit.BookEnumerate
