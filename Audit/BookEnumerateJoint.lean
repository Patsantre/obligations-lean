import Audit.BookEnumerateWindows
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

theorem supply_exists (v : validAt R P B₀ r) :
    ∃ init, supplied p out a b other cut day amount terms r s init := by
  obtain ⟨start,h⟩ := seed_exists R W B₀ r v
    (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
  refine ⟨start,fun q m => h q ?_⟩
  change flexible (leader q) = false
  rw [canonical q (List.mem_filter.mp m).1]
  have g := (List.mem_filter.mp m).2
  simpa using g

theorem anyKeys (ord : b ≤ a) (fixed : staticRows s)
    (valid : validAt R P B₀ r)
    (h : supplied p out a b other cut day amount terms r s seed) :
    G ↔ Nonempty (Full V) ∧
      ∀ keys, run p out a b other cut day amount terms r s eqV keys (fun q => seed (leader q)) = true := by
  let rows := build R W B₀ r (fun q => seed (leader q))
  have exactRows : lists R W B₀ r rows := build_exact R W B₀ r _
    valid (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
    (fromRoots p out a b other cut day amount terms r s seed h)
  constructor
  · intro good
    obtain ⟨_,o,w⟩ := (anchor105 p out a b other cut day amount terms r s ord fixed []).mp good
    exact ⟨⟨o⟩,@every _ _ _ _ _ R W B₀ r eqV.test
      (fun q => BookFill.active p out a b other cut day amount terms s q B₀) rows exactRows o w⟩
  rintro ⟨inh,yes⟩
  obtain ⟨keys,_,det⟩ := finiteKeys ((table rows).bind id)
  exact (raw105 p out a b other cut day amount terms r s eqV ord fixed valid rows exactRows _
    (@reduced _ _ eqV.test keys rows det)).mpr ⟨inh,yes keys⟩

theorem roots105 (debt : out.file.loan.id = p.opening.loan.id)
    (undertaking : out.file.terms.id = p.opening.terms.id)
    (before : due p p.opening = .ok a) (after : due p (first p) = .ok b)
    (ord : b ≤ a) (now : out.file.collectiblePrincipal day p.demand none p.imputation = .ok amount)
    (fixed : staticRows s) (valid : validAt R P B₀ r)
    (h : supplied p out a b other cut day amount terms r s seed) (all : ∀ k, k ∈ ks) :
    archive p out a b other cut day amount terms r s ↔ Nonempty (Full V) ∧
      run p out a b other cut day amount terms r s eqV ks (fun q => seed (leader q)) = true :=
  archive105 p out a b other cut day amount terms r s eqV ks _ debt undertaking before after
    ord now fixed valid (fromRoots p out a b other cut day amount terms r s seed h) all

end Obligations.Audit.BookEnumerate
