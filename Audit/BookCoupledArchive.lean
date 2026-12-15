import Audit.BookCoupledBuild
namespace Obligations.Audit.BookCoupled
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
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


open ParagraphFields BookCoherence
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Mark" => BookBasis.docketMark (X := X) out cut day amount
local notation "Hist" => Lawsuits Id Party
local notation "At" => stamp cut day
local notation "Sig" => fun xs : Hist => Assessment.history (docket out cut day amount xs)
local notation "Inputs" => fun j xs => inputs R F ((AtD) xs) j

local notation "Rule" => permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

def connected (o : Full V) := Joined (edge (Sig) (Inputs) ((Rule) o))
local notation "Path" => connected p out a b other cut day amount terms r s

theorem components105 :
    (Archive) ↔ (Valid) ∧ ∃ o : Full V, ∀ xs, ∃ n, ∀ ys, (Path) o xs ys →
      common R F ((AtD) ys) (setSurviving o n) := by
  rw [dynamic]
  apply and_congr_right
  intro _
  apply exists_congr
  intro o
  rw [linked _ _ _ (report_rigid p out a b other cut day amount terms s o)]
  change simultaneous _ _ ↔ _
  rw [components]
  simp only [available,common105,connected]

theorem bounded105 :
    (Archive) ↔ (Valid) ∧ ∃ o : Full V, samples (Sig) (Inputs) ((Rule) o) amount := by
  rw [dynamic]
  apply and_congr_right
  intro _
  apply exists_congr
  intro o
  exact limited _ _ _ amount (report_rigid p out a b other cut day amount terms s o)
    (cap105 p out a b other cut day amount terms r s o)

theorem silent (o : Full V) (j : Slot R) (xs : Hist) :
    neutral ((Rule) o) j ((Inputs) j xs) ↔
      ∃ x, Witness (localAt R F j).model ((Inputs) j xs) x ∧
        extendsReport o (((W).source j).report x) ∧
        ((W).source j).report x (.inl .surviving) = none := by
  constructor
  · rintro ⟨x,h⟩
    have mute : ((W).source j).report x (.inl .surviving) = none := by
      cases e : ((W).source j).report x (.inl .surviving) with
      | none => rfl
      | some v =>
        have bad : some (0 : Nat) = some 1 :=
          ((h 0).2 _ _ e).trans ((h 1).2 _ _ e).symm
        contradiction
    refine ⟨x,(h 0).1,?_,mute⟩
    rintro (k|k) v e
    · cases k <;> first | exact (h 0).2 _ _ e | rw [mute] at e; contradiction
    exact (h 0).2 _ _ e
  rintro ⟨x,w,g,m⟩
  refine ⟨x,fun n => ⟨w,?_⟩⟩
  rintro (k|k) v e
  · cases k <;> first | exact g _ _ e | rw [m] at e; contradiction
  exact g _ _ e

end Obligations.Audit.BookCoupled
