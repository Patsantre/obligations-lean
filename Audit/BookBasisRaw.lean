import Audit.BookBasisCommon
namespace Obligations.Audit.BookBasis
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

open ParagraphFields
local notation "Keys" => BookSuretyPayment.Key ⊕ X
local notation "Rows" => Paragraph → List (Report (Keys) (Value V))
structure Equality (V : X → Type) where
  test : ∀ k : BookSuretyPayment.Key ⊕ X, DecidableEq (Value V k)


def passes (eqV : Equality V) (ks : List (Keys)) (rows : Rows) := !(@search _ _ eqV.test ks (table rows)).isEmpty

theorem raw105 (eqV : Equality V) (ord : b ≤ a) (fixed : staticRows s)
    (valid : validAt R P B₀ r) (rows : Rows) (exactRows : lists R W B₀ r rows)
    (ks : List (Keys)) (enough : covered rows ks) :
    works R P (histories cut day) r ↔ Nonempty (Full V) ∧ passes eqV ks rows = true := by
  rw [anchor105 p out a b other cut day amount terms r s ord fixed [],atFile,and_iff_right valid]
  rw [@common_test _ _ _ _ _ R W B₀ r eqV.test (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
    rows exactRows ks enough]
  unfold passes
  cases @search _ _ eqV.test ks (table rows) <;> simp [List.isEmpty]

theorem finite105 (eqV : Equality V) (ord : b ≤ a) (fixed : staticRows s) :
    works R P (histories cut day) r ↔ validAt R P B₀ r ∧ Nonempty (Full V) ∧
      ∃ (rows : Rows) (ks : List (Keys)), lists R W B₀ r rows ∧ covered rows ks ∧
        ks.length ≤ ((table rows).bind id).length * ((table rows).bind id).length ∧
        passes eqV ks rows = true := by
  constructor
  · intro good
    have v := good.1 B₀ rfl
    obtain ⟨rows,exactRows⟩ := finiteLists R W B₀ r v
      (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
    obtain ⟨ks,le,enough⟩ := finiteKeys ((table rows).bind id)
    obtain ⟨inh,hit⟩ := (raw105 p out a b other cut day amount terms r s eqV ord fixed v
      rows exactRows ks enough).mp good
    exact ⟨v,inh,rows,ks,exactRows,enough,le,hit⟩
  rintro ⟨v,inh,rows,ks,exactRows,enough,_,hit⟩
  exact (raw105 p out a b other cut day amount terms r s eqV ord fixed v rows exactRows ks enough).mpr
    ⟨inh,hit⟩

end Obligations.Audit.BookBasis
