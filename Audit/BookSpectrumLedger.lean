import Audit.BookSpectrumCheck
namespace Obligations.Audit.BookSpectrum
open BookFill BookCoupled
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
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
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

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

def tracks (ks : List (Keys)) :=
  ∀ (xs : Hist) (j : Slot R) (x : Answer R F j),
    Witness (localAt R F j).model ((Inputs) j xs) x →
    ∀ k v, ((W).source j).report x k = some v → k ≠ .inl .surviving → k ∈ ks

theorem from_world (ks : List (Keys))
    (support : tracks p out a b other cut day amount terms r s ks)
    (w : Worlds) (ok : (OK) w) (base : Full V) (eq : same ks ((Read) w []) base) :
    coordinated (Sig) (Inputs) ((Rule) base) := by
  have each (xs : Hist) (j : Slot R) :
      ∃ x, (Sheet) w xs (.inr j) = some x ∧
        Witness (localAt R F j).model ((Inputs) j xs) x ∧
        extendsReport ((Read) w xs) (((W).source j).report x) := by
    obtain ⟨_,i,e⟩ := j
    subst_vars
    exact ok ((At) xs) rfl i (BookFill.active p out a b other cut day amount terms s i.1 _)
  let ans := fun j xs => (each xs j).choose
  let n : Hist → Nat := fun xs => ans U xs
  have hit (xs) : (Read) w xs (.inl .surviving) = some (n xs) :=
    (each xs U).choose_spec.2.2 (.inl .surviving) _ rfl
  refine ⟨n,ans,?_,?_,?_⟩
  · intro xs ys e
    have a₀ : (Read) w xs (.inl .surviving) = (Read) w ys (.inl .surviving) :=
      congrArg (fun z => w ⟨.inl (.inl .surviving),some z⟩) e
    exact Option.some.inj ((hit xs).symm.trans (a₀.trans (hit ys)))
  · intro j xs ys e
    have a₀ : (Sheet) w xs (.inr j) = (Sheet) w ys (.inr j) :=
      congrArg (fun z => w ⟨.inr j,z⟩) e
    exact Option.some.inj ((each xs j).choose_spec.1.symm.trans
      (a₀.trans (each ys j).choose_spec.1))
  intro xs j
  have f := (each xs j).choose_spec.2
  refine ⟨f.1,?_⟩
  intro k v e
  have g := f.2 k v e
  rw [same_sheet p out a b other cut day amount terms r s w xs (n xs) (hit xs)] at g
  by_cases h : k = .inl .surviving
  · subst k; exact g
  have off (u : Full V) : setSurviving u (n xs) k = u k := by
    cases k with
    | inr => rfl
    | inl i => cases i <;> first | rfl | exact False.elim (h rfl)
  rw [off] at g ⊢
  exact (eq k (support xs j _ f.1 k v e h)).symm.trans g

end Obligations.Audit.BookSpectrum
