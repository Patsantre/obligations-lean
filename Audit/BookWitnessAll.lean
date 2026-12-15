import Audit.BookCoreTests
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

theorem no_false {Key : Type} {Val : Key → Type} [∀ k, DecidableEq (Val k)]
    (keys : List Key) (data : Paragraph → List (Report Key Val))
    (qs : List Paragraph) (yes : fits data qs) : diagnose (testRows keys data) qs = none := by
  obtain ⟨z,hit⟩ := yes
  have ok : ∀ row ∈ qs.map data, ∃ f ∈ row, extendsReport z f := by
    intro row m
    obtain ⟨q,b,rfl⟩ := List.mem_map.mp m
    exact hit q b
  obtain ⟨xs,m,_⟩ := @BookBasis.complete _ _ ‹∀ k, DecidableEq (Val k)› keys (qs.map data) z ok
  have passes : @testRows _ _ ‹∀ k, DecidableEq (Val k)› keys data qs = true := by
    unfold testRows
    cases e : @BookBasis.search _ _ ‹∀ k, DecidableEq (Val k)› keys (qs.map data) with
    | nil => rw [e] at m; cases m
    | cons => rfl

  unfold diagnose
  rw [if_pos passes]


local notation "Data" => Facts p out a b other cut day amount terms r s
local notation "Calc" => BookDerive.rows p out a b other cut day amount terms r s
local notation "Ok" => consistent p out a b other cut day amount terms r s
local notation "Found" => conflict p out a b other cut day amount terms r s

def clean :=
  validAt R P B₀ r ∧ (Ok) ParagraphReview.paragraphs ∧
  ∀ facts : Data, lists R W B₀ r ((Calc) facts) ∧
    ∀ eqV : Equality V, ∀ ks, (Found) eqV ks facts = none

theorem clean_of_works (good : G) : clean p out a b other cut day amount terms r s := by
  obtain ⟨v,o,h⟩ := (BookColumns.compatible ..).mp good B₀ rfl
  have yes : (Ok) ParagraphReview.paragraphs := by
    refine ⟨o,?_⟩
    intro q _
    obtain ⟨x,w,g⟩ := h (q,()) (BookFill.active p out a b other cut day amount terms s q B₀)
    exact ⟨_,⟨x,w,rfl⟩,g⟩
  refine ⟨v,yes,fun facts => ⟨BookDerive.exact105 p out a b other cut day amount terms r s facts v,?_⟩⟩
  intro eqV ks
  rw [← local_exact p out a b other cut day amount terms r s facts v] at yes
  exact @no_false _ _ eqV.test (@fields _ _ eqV.test ks ((Calc) facts)) ((Calc) facts) ParagraphReview.paragraphs yes

end Obligations.Audit.BookWitness
