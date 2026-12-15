import Audit.BookCoupledFinite
import Audit.BookCoupledSeparation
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

open BookBasis
local notation "Rows" => Paragraph → List (Report (Keys) (Value V))

theorem decision105 {I : Type} (ids : List I) (all : ∀ i, i ∈ ids)
    (eqV : Equality V) (ks : List (Keys)) (base : Full V)
    (facts : BookDerive.Facts p out a b other cut day amount terms r s)
    (rs : Rows) (built : rs = BookDerive.rows p out a b other cut day amount terms r s facts)
    (enough : covered rs ks) (cov : coversShared p out a b other cut day amount terms r s rs base)
    (v : Valid)
    (encode : Hist → I) (exampleOf : I → Hist)
    (c : Full V → I → I → Bool) (d : Full V → I → List Nat)
    (cover : ∀ o ∈ candidates rs eqV ks base, ∀ i n,
      accepts (Inputs) ((Rule) o) (exampleOf i) n → n ∈ d o i)
    (transferable : ∀ o ∈ candidates rs eqV ks base, ∀ x n,
      n ∈ d o (encode x) → accepts (Inputs) ((Rule) o) x n)
    (lift : ∀ o ∈ candidates rs eqV ks base, ∀ i j, c o i j = true →
      Joined (edge (Sig) (Inputs) ((Rule) o)) (exampleOf i) (exampleOf j))
    (down : ∀ o ∈ candidates rs eqV ks base, ∀ x y, edge (Sig) (Inputs) ((Rule) o) x y →
      Joined (fun i j => c o i j = true) (encode x) (encode y)) :
    (Archive) ↔ (candidates rs eqV ks base).any (fun o => scan (c o) (d o) ids) = true := by
  have good : lists R W B₀ r rs := by
    rw [built]
    exact BookDerive.exact105 _ _ _ _ _ _ _ _ _ _ _ facts (v _ rfl)
  rw [catalog105 _ _ _ _ _ _ _ _ _ _ _ rs good eqV ks enough base cov,
    and_iff_right v,List.any_eq_true]
  apply exists_congr
  intro o
  apply and_congr_right
  intro m
  have g := representative _ _ _ _ encode exampleOf ids all
    (cover o m) (transferable o m) (lift o m) (down o m)
  rw [g,← limited _ _ _ amount (report_rigid p out a b other cut day amount terms s o)
    (cap105 p out a b other cut day amount terms r s o),
    linked _ _ _ (report_rigid p out a b other cut day amount terms s o)]
  rfl

end Obligations.Audit.BookCoupled
