import Audit.BookDeriveRows
namespace Obligations.Audit.BookDerive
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

local notation "Data" => Facts p out a b other cut day amount terms r s
local notation "Calc" => seedOf p out a b other cut day amount terms r s
variable (eqV : Equality V) (ks : List (BookSuretyPayment.Key ⊕ X))

theorem review105 (facts : Data) (valid : validAt R P B₀ r)
    (all : ∀ k, k ∈ ks) (proposed : Rows) :
    inspect p out a b other cut day amount terms r s eqV ks ((Calc) facts) proposed = true ↔
      lists R W B₀ r proposed :=
  inspect105 p out a b other cut day amount terms r s eqV ks _ valid
    (certified105 p out a b other cut day amount terms r s facts valid) all proposed

theorem decide105 (facts : Data) (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (valid : validAt R P B₀ r)
    (all : ∀ k, k ∈ ks) :
    archive p out a b other cut day amount terms r s ↔
      Nonempty (Full V) ∧ run p out a b other cut day amount terms r s eqV ks ((Calc) facts) = true :=
  archive105 p out a b other cut day amount terms r s eqV ks _ debt undertaking before after ord now
    fixed valid (certified105 p out a b other cut day amount terms r s facts valid) all

theorem canonical105 (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (valid : validAt R P B₀ r)
    (all : ∀ k, k ∈ ks) :
    archive p out a b other cut day amount terms r s ↔
      Nonempty (Full V) ∧ run p out a b other cut day amount terms r s eqV ks ((Calc) (classicalFacts p out a b other cut day amount terms r s)) = true :=
  decide105 p out a b other cut day amount terms r s eqV ks _ debt undertaking before after ord now
    fixed valid all

end Obligations.Audit.BookDerive
