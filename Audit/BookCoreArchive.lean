import Audit.BookCoreSearch
namespace Obligations.Audit.BookCore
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

local notation "Data" => Facts p out a b other cut day amount terms r s
local notation "Calc" => BookDerive.rows p out a b other cut day amount terms r s
variable (eqV : Equality V) (ks : List (BookSuretyPayment.Key ⊕ X))

def conflict (facts : Data) :=
  @locate _ _ eqV.test (@fields _ _ eqV.test ks ((Calc) facts)) ((Calc) facts)

def consistent (qs : List Paragraph) :=
  ∃ o : Full V, ∀ q ∈ qs, ∃ f, issued R W B₀ r q f ∧ extendsReport o f

theorem local_exact (facts : Data) (valid : validAt R P B₀ r) :
    fits ((Calc) facts) = consistent p out a b other cut day amount terms r s := by
  funext qs
  unfold fits consistent
  apply propext
  have e := BookDerive.exact105 p out a b other cut day amount terms r s facts valid
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o,fun q m => ?_⟩
    obtain ⟨f,b,z⟩ := h q m
    exact ⟨f,(e q f).mp b,z⟩
  · rintro ⟨o,h⟩
    refine ⟨o,fun q m => ?_⟩
    obtain ⟨f,b,z⟩ := h q m
    exact ⟨f,(e q f).mpr b,z⟩

theorem necessary (facts : Data) (valid : validAt R P B₀ r) (all : ∀ k, k ∈ ks)
    (full : Nonempty (Full V)) (ys : List Paragraph)
    (found : conflict p out a b other cut day amount terms r s eqV ks facts = some ys) :
    irreducible (consistent p out a b other cut day amount terms r s) ys := by
  rw [← local_exact p out a b other cut day amount terms r s facts valid]
  exact (@located _ _ eqV.test _ _ full (@enough _ _ eqV.test ks all ((Calc) facts))).2 ys found

theorem clear105 (facts : Data) (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (valid : validAt R P B₀ r)
    (all : ∀ k, k ∈ ks) (full : Nonempty (Full V)) :
    conflict p out a b other cut day amount terms r s eqV ks facts = none ↔
    archive p out a b other cut day amount terms r s := by
  let data := (Calc) facts
  let keys := @fields _ _ eqV.test ks data
  have cover := @enough _ _ eqV.test ks all data
  rw [decide105 p out a b other cut day amount terms r s eqV ks facts debt undertaking before after
    ord now fixed valid all,and_iff_right full]
  exact ((@located _ _ eqV.test keys data full cover).1).trans
    (@test_exact _ _ eqV.test keys data full cover ParagraphReview.paragraphs).symm

end Obligations.Audit.BookCore
