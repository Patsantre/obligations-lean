import Audit.BookCoupledSlot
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

local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
def read (w : Worlds) (xs : Hist) : Full V := IdentityCompact.global R F ((Sheet) w xs)

local notation "Read" => read p out a b other cut day amount terms r s

theorem same_sheet (w : Worlds) (xs : Hist) (n : Nat)
    (h : (Read) w xs (.inl .surviving) = some n) :
    (Read) w xs = setSurviving ((Read) w []) n := by
  funext k
  cases k with
  | inr => rfl
  | inl k => cases k <;> first | rfl | exact h

theorem unpack (h : Archive) : ∃ o : Full V, coordinated (Sig) (Inputs) ((Rule) o) := by
  obtain ⟨_,w,ok⟩ := h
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
  refine ⟨(Read) w [],n,ans,?_,?_,?_⟩
  · intro xs ys e
    have eq : (Read) w xs (.inl .surviving) = (Read) w ys (.inl .surviving) :=
      congrArg (fun z => w ⟨.inl (.inl .surviving),some z⟩) e
    exact Option.some.inj ((hit xs).symm.trans (eq.trans (hit ys)))
  · intro j xs ys e
    have eq : (Sheet) w xs (.inr j) = (Sheet) w ys (.inr j) :=
      congrArg (fun z => w ⟨.inr j,z⟩) e
    exact Option.some.inj ((each xs j).choose_spec.1.symm.trans
      (eq.trans (each ys j).choose_spec.1))
  intro xs j
  have f := (each xs j).choose_spec.2
  refine ⟨f.1,?_⟩
  rw [← same_sheet p out a b other cut day amount terms r s w xs (n xs) (hit xs)]
  exact f.2

end Obligations.Audit.BookCoupled
