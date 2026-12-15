import Audit.BookSpectrumBoundary
namespace Obligations.Audit.BookSpectrum
open BookFill BookCoupled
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
local notation "W" => BookSuretyPayment.whole p out a b other cut day amount D
local notation "F" => BookColumns.book R W
local notation "U" => index R (paragraph Tag.suit,())
local notation "AtD" => fun xs => assess (stamp cut day xs) r
set_option maxHeartbeats 3000000
local notation "G" => works R (BookColumns.plan R W) (BookChronology.histories cut day) r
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

local notation "Rule" => BookCoupled.permits p out a b other cut day amount terms s
set_option quotPrecheck false
local notation "Valid" => (∀ u, BookChronology.histories cut day u → validAt R P u r)
local notation "Archive" => BookBasis.archive p out a b other cut day amount terms r s
local notation "Worlds" => World R P (Option SuretyConsistency.FilingBounds)

local notation "Read" => BookCoupled.read p out a b other cut day amount terms r s
local notation "Scope" => @BookChronology.histories Id Party cut day
local notation "Sheet" => fun w xs => atHistory R P (Mark) r ((At) xs) w
local notation "OK" => fun w => ∀ u, (Scope) u → ∀ i, answers R P (Mark) r u i w
local notation "Pairs" => (Keys) × Option SuretyConsistency.FilingBounds

local notation "Links" => fun o => edge (Sig) (Inputs) ((Rule) o)
local notation "Accepts" => fun o => BookCoupled.accepts (Inputs) ((Rule) o)

theorem finite105 (v : Valid) (ks : List (Pairs)) :
    ∃ xs : List (Subtype (Scope)), ∀ w,
      (∀ b ∈ xs, ∀ i, answers R P (Mark) r b.val i w) →
      ∃ y, BookSpectrum.agrees R P ks y w ∧ (OK) y :=
  finite_scope R P (Mark) r (Scope) v ks

theorem summary105 (o : Full V) :
    ∃ rs, complete ((Links) o) ((Accepts) o) amount rs ∧
      ∀ test : (Hist) → Nat → Bool, (∀ i n, test i n = true ↔ (Accepts) o i n) →
        (check amount test rs = true ↔ coordinated (Sig) (Inputs) ((Rule) o)) := by
  have cap := cap105 p out a b other cut day amount terms r s o
  obtain ⟨rs,h⟩ := compress ((Links) o) ((Accepts) o) amount cap
  refine ⟨rs,h,fun test g => ?_⟩
  rw [check_exact _ _ _ _ g cap _ h,
    linked _ _ _ (report_rigid p out a b other cut day amount terms s o)]
  rfl

theorem archive105 (v : Valid) (test : Full V → (Hist) → Nat → Bool)
    (exact : ∀ o i n, test o i n = true ↔ (Accepts) o i n) :
    ∃ summaries : Full V → List ((Hist) × List (Hist)),
      (∀ o, complete ((Links) o) ((Accepts) o) amount (summaries o)) ∧
      ((Archive) ↔ ∃ o, check amount (test o) (summaries o) = true) := by
  have h := summary105 p out a b other cut day amount terms r s
  refine ⟨fun o => (h o).choose,fun o => (h o).choose_spec.1,?_⟩
  rw [dynamic,and_iff_right v]
  exact exists_congr fun o => ((h o).choose_spec.2 _ (exact o)).symm

end Obligations.Audit.BookSpectrum
