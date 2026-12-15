import Audit.BookEffectiveBoundary
namespace Obligations.Audit.BookEffective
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

open SuretyConsistency (FilingBounds)
local notation "Here" => fun w xs => ∀ i, answers R P (Mark) r ((At) xs) i w
local notation "One" => fun w xs j => ∃ x, (Sheet) w xs (.inr j) = some x ∧
  Witness (localAt R F j).model ((Inputs) j xs) x ∧
  extendsReport ((Read) w xs) (((W).source j).report x)

def realizes (q : Hist → Nat → Prop) :=
  (Valid) ∧ ∃ w : Worlds, (OK) w ∧
    ∀ xs n, q xs n → (Read) w xs (.inl .surviving) = some n

theorem criterion (fixed : staticRows s) (q : Hist → Nat → Prop) :
    realizes p out a b other cut day amount terms r s q ↔
    (Archive) ∧ (∀ xs n, q xs n → legal ((Sig) xs) n) ∧
    ∀ xs n ys m, q xs n → q ys m → (Sig) xs = (Sig) ys → n = m := by
  constructor
  · rintro ⟨v,w,h,t⟩
    have get (xs n) (a₁ : q xs n) :
        value p out a b other cut day amount terms s w ((Sig) xs) = n ∧ legal ((Sig) xs) n := by
      obtain ⟨hit,ok⟩ := recorded p out a b other cut day amount terms r s xs w (h ((At) xs) rfl)
      have e := Option.some.inj (hit.symm.trans (t xs n a₁))
      exact ⟨e,e ▸ ok⟩
    refine ⟨⟨v,w,h⟩,fun xs n hx => (get xs n hx).2,?_⟩
    intro xs n ys m hx hy eq
    exact (get xs n hx).1.symm.trans
      ((congrArg (value p out a b other cut day amount terms s w) eq).trans (get ys m hy).1)
  rintro ⟨⟨v,w,h⟩,bounds,agree⟩
  let ask := fun d => ∃ n, ∃ xs, q xs n ∧ (Sig) xs = d
  letI decAsk : ∀ d, Decidable (ask d) := fun _ => Classical.propDecidable _
  let f := fun d : FilingBounds => if e : ask d then e.choose else min d.collectible d.lower
  have fit (xs : Hist) : (B) xs (f ((Sig) xs)) := by
    dsimp only [f]
    split
    · next e =>
      obtain ⟨ys,hy,eq⟩ := e.choose_spec
      have ok := bounds ys _ hy
      rw [eq] at ok
      exact ok
    exact (BookChronology.range cut day amount _ _).mp
      (endpoints cut day amount _ (summary_ok out cut day xs).2).1
  refine ⟨v,_,extend p out a b other cut day amount terms r s fixed w (h B₀ rfl) f fit,?_⟩
  intro xs n hx
  rw [read_patch]
  have e : ask ((Sig) xs) := ⟨n,xs,hx,rfl⟩
  have eq : f ((Sig) xs) = n := by
    dsimp only [f]
    rw [dif_pos e]
    obtain ⟨ys,hy,same⟩ := e.choose_spec
    exact agree ys _ xs _ hy hx same
  exact congrArg some eq

def two {H : Type} (x : H) (n : Nat) (y : H) (m : Nat) (z : H) (l : Nat) :=
  (z = x ∧ l = n) ∨ (z = y ∧ l = m)

theorem pairwise105 (fixed : staticRows s) (q : Hist → Nat → Prop) :
    realizes p out a b other cut day amount terms r s q ↔
    (Archive) ∧ ∀ xs n ys m, q xs n → q ys m →
      realizes p out a b other cut day amount terms r s (two xs n ys m) := by
  constructor
  · rintro ⟨v,w,h,t⟩
    refine ⟨⟨v,w,h⟩,?_⟩
    intro xs n ys m hx hy
    refine ⟨v,w,h,?_⟩
    rintro z l (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact t z l hx
    exact t z l hy
  rintro ⟨base,pairs⟩
  apply (criterion p out a b other cut day amount terms r s fixed q).mpr
  refine ⟨base,?_,?_⟩
  · intro xs n hx
    exact ((criterion p out a b other cut day amount terms r s fixed _).mp (pairs xs n xs n hx hx)).2.1 xs n (.inl ⟨rfl,rfl⟩)
  intro xs n ys m hx hy
  exact ((criterion p out a b other cut day amount terms r s fixed _).mp (pairs xs n ys m hx hy)).2.2
    xs n ys m (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)

end Obligations.Audit.BookEffective
