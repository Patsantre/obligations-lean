import Audit.BookCoupledCatalog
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

theorem separation105 (o : Full V) (h : coordinated (Sig) (Inputs) ((Rule) o))
    (xs ys : Hist) (gap : hi amount (summaryOf out cut day xs) < lo amount (summaryOf out cut day ys))
    (j : Slot R) (eq : (Inputs) j xs = (Inputs) j ys) :
    neutral ((Rule) o) j ((Inputs) j xs) := by
  obtain ⟨n,f,g⟩ := (linked _ _ _ (report_rigid p out a b other cut day amount terms s o)).mp h
  have bounds (z) : (B) z (n z) := by
    obtain ⟨v,w,m⟩ := f z U
    change Nat at v
    have e : some (n z) = some v := m (.inl .surviving) _ rfl
    rw [Option.some.inj e]
    exact (BookChronology.range ..).mp w
  apply Classical.byContradiction
  intro no
  have same := g xs ys (.inr ⟨j,eq,no⟩)
  have a₀ := (bounds xs).2
  have b₀ := (bounds ys).1
  omega


end Obligations.Audit.BookCoupled
