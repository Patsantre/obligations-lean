import Audit.BookEnumerateFields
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

def inspect (proposed : Rows) := @verify _ _ eqV.test ks Generated proposed

theorem inspect105 (valid : validAt R P B₀ r) (ok : certified R W B₀ r seed)
    (all : ∀ k, k ∈ ks) (proposed : Rows) :
    inspect p out a b other cut day amount terms r s eqV ks seed proposed = true ↔
      lists R W B₀ r proposed := by
  have correct := build_exact R W B₀ r seed valid
    (fun q => BookFill.active p out a b other cut day amount terms s q B₀) ok
  rw [inspect,@verify_exact _ _ eqV.test ks all]
  exact forall_congr' fun q => forall_congr' fun f =>
    iff_congr Iff.rfl (correct q f)

def run := passes eqV (@fields _ _ eqV.test ks Generated) Generated

theorem run105 (ord : b ≤ a) (fixed : staticRows s)
    (valid : validAt R P B₀ r) (ok : certified R W B₀ r seed) (all : ∀ k, k ∈ ks) :
    G ↔ Nonempty (Full V) ∧ run p out a b other cut day amount terms r s eqV ks seed = true :=
  raw105 p out a b other cut day amount terms r s eqV ord fixed valid Generated
    (build_exact R W B₀ r seed valid
      (fun q => BookFill.active p out a b other cut day amount terms s q B₀) ok)
    _ (@enough _ _ eqV.test ks all Generated)

theorem archive105 (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (valid : validAt R P B₀ r) (ok : certified R W B₀ r seed)
    (all : ∀ k, k ∈ ks) :
    archive p out a b other cut day amount terms r s ↔
      Nonempty (Full V) ∧ run p out a b other cut day amount terms r s eqV ks seed = true := by
  rw [oneFile p out a b other cut day amount terms r s debt undertaking before after ord now fixed [],
    ← anchor105 p out a b other cut day amount terms r s ord fixed []]
  exact run105 p out a b other cut day amount terms r s eqV ks seed ord fixed valid ok all

end Obligations.Audit.BookEnumerate
