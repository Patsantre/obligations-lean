import Audit.BookEliminateCriterion
import Audit.BookDeriveArchive
namespace Obligations.Audit.BookEliminate
set_option quotPrecheck false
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
set_option maxHeartbeats 1500000
local notation "G" => works R (BookColumns.plan R W) (histories cut day) r
local notation "B" => fun xs n => lo amount (summaryOf out cut day xs) ≤ n ∧ n ≤ hi amount (summaryOf out cut day xs)
set_option maxRecDepth 8192
local notation "P" => BookColumns.plan R W
local notation "B₀" => stamp cut day ([] : Lawsuits Id Party)


theorem dynamic105 :
    BookBasis.archive p out a b other cut day amount terms r s ↔
      screened R P (BookBasis.docketMark (X := X) out cut day amount) r (histories cut day) :=
  (screen_exact ..).symm

open ParagraphFields
theorem local105 (facts : BookDerive.Facts p out a b other cut day amount terms r s)
    (valid : validAt R P B₀ r)
    (eqV : BookBasis.Equality V) (ks : List (BookSuretyPayment.Key ⊕ X))
    (enough : BookBasis.detects ((BookBasis.table (BookDerive.rows p out a b other cut day amount terms r s facts)).bind id) ks) :
    (∃ o, common R F (assess B₀ r) o) ↔
      Nonempty (Full V) ∧ @inspect _ _ eqV.test ks (BookBasis.table (BookDerive.rows p out a b other cut day amount terms r s facts)) = true := by
  have eq : (∃ o, common R F (assess B₀ r) o) ↔ joint (BookBasis.table (BookDerive.rows p out a b other cut day amount terms r s facts)) :=
    exists_congr fun o => BookBasis.table_exact R W B₀ r
      (fun q => BookFill.active p out a b other cut day amount terms s q B₀) _
      (BookDerive.exact105 p out a b other cut day amount terms r s facts valid) o
  rw [eq]
  constructor
  · intro a
    exact ⟨⟨a.choose⟩,@necessary _ _ eqV.test ks _ a⟩
  rintro ⟨h,g⟩
  exact @sufficient _ _ eqV.test ks _ h enough g

end Obligations.Audit.BookEliminate
