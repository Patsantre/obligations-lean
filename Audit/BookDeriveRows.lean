import Audit.BookDeriveRegistry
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

local notation "Ix" => fun q => index R (q,())
local notation "A₀" => inputs R F ((AtD) [])
def Facts := ∀ q : Paragraph, Needed (number R ((Ix) q)) ((F).args ((Ix) q)) ((A₀) ((Ix) q))
local notation "Data" => Facts p out a b other cut day amount terms r s

noncomputable def classicalFacts : Data := fun _ => classicalInput _ _ _

def seedOf (facts : Data) (q : Paragraph) : Report Keys (Value V) :=
  let i := (Ix) q
  match runOne (number R i) ((F).args i) ((A₀) i) (facts q) with
  | none => fun _ => none
  | some x => (F).write (q,()) x

local notation "Calc" => seedOf p out a b other cut day amount terms r s
theorem certified105 (facts : Data) (valid : validAt R P B₀ r) :
    certified R W B₀ r ((Calc) facts) := by
  intro q pin
  let i := (Ix) q
  have root : number R i ∈ rootsNeeded := by
    change flexible (leader q) = false at pin
    exact List.mem_filter.mpr ⟨leader_root q,by change (!flexible (leader q)) = true; simp [pin]⟩
  have v := valid (q,()) (BookFill.active p out a b other cut day amount terms s q B₀)
  obtain ⟨y,e,w⟩ := sound (number R i) ((F).args i) ((A₀) i) (facts q) root v.1
  refine ⟨y,w,?_⟩
  unfold seedOf
  simp only [e]
def rows (facts : Data) := build R W B₀ r ((Calc) facts)
theorem exact105 (facts : Data) (valid : validAt R P B₀ r) :
    lists R W B₀ r (rows p out a b other cut day amount terms r s facts) :=
  build_exact R W B₀ r _ valid (fun q => BookFill.active p out a b other cut day amount terms s q B₀)
    (certified105 p out a b other cut day amount terms r s facts valid)

end Obligations.Audit.BookDerive
