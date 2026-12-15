import Audit.BookWitnessCase
namespace Obligations.Audit.BookWitness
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
open BookEnumerate
set_option maxHeartbeats 1800000
open BookDerive
open BookCore

local notation "Data" => Facts p out a b other cut day amount terms r s
local notation "Calc" => BookDerive.rows p out a b other cut day amount terms r s
local notation "Found" => conflict p out a b other cut day amount terms r s

def screening :=
  validAt R P B₀ r ∧ Nonempty (Full V) ∧
  ∀ facts : Data, ∀ eqV : Equality V, ∀ ks, (Found) eqV ks facts = none

theorem clean_screen (h : clean p out a b other cut day amount terms r s) :
    screening p out a b other cut day amount terms r s := by
  obtain ⟨v,⟨o,_⟩,g⟩ := h
  exact ⟨v,⟨o⟩,fun f => (g f).2⟩

theorem screen_exact (ord : b ≤ a) (fixed : staticRows s) :
    screening p out a b other cut day amount terms r s ↔ G := by
  refine ⟨?_,fun g => clean_screen p out a b other cut day amount terms r s
    (clean_of_works p out a b other cut day amount terms r s g)⟩
  rintro ⟨v,full,h⟩
  let eqV : Equality V := ⟨fun _ => Classical.typeDecidableEq _⟩
  let f := classicalFacts p out a b other cut day amount terms r s
  let data := (Calc) f
  obtain ⟨ks,_,cov⟩ := finiteKeys ((table data).bind id)
  let keys := @fields _ _ eqV.test ks data
  have cover : covered data keys := by
    intro x mx y my z
    obtain ⟨k,b,e⟩ := cov x mx y my z
    exact ⟨k,(@fields_exact _ _ eqV.test ks data k).mpr ⟨b,x,mx,y,my,e⟩,e⟩
  have ok := (@located _ _ eqV.test keys data full cover).1.mp (h f eqV ks)
  have yes := (@test_exact _ _ eqV.test keys data full cover ParagraphReview.paragraphs).mpr ok
  exact (raw105 p out a b other cut day amount terms r s eqV ord fixed v data
    (BookDerive.exact105 p out a b other cut day amount terms r s f v) keys cover).mpr ⟨full,yes⟩

end Obligations.Audit.BookWitness
