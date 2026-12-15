import Audit.BookCoupledIntegration
namespace Obligations.Audit.BookCoupled
open BookFill BookFill.Identity
set_option maxRecDepth 8192
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 3600000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day


local notation "Sig" => fun xs : Lawsuits Id Party => Assessment.history (docket d.out d.cut d.day d.amount xs)
local notation "Inputs" => fun j xs => inputs R F ((A) xs) j
local notation "Rule" => permits d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows

def separated (xs ys : Lawsuits Id Party) :=
  ∃ o : Full d.V, samples (Sig) (Inputs) ((Rule) o) d.amount ∧
    ∀ j : Slot R, (Inputs) j xs = (Inputs) j ys →
      ∃ x, Witness (localAt R F j).model ((Inputs) j xs) x ∧
        ParagraphFields.extendsReport o (((W).source j).report x) ∧
        ((W).source j).report x (.inl .surviving) = none

theorem separate (xs ys : Lawsuits Id Party)
    (gap : hi d.amount (summaryOf d.out d.cut d.day xs) < (L) ys) : separated d xs ys := by
  have h : BookBasis.archive d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows :=
    by
      have eq : BookBasis.docketMark (X := d.X) d.out d.cut d.day d.amount = byDocket d := by
        funext b k
        cases k with
        | inl k => cases k <;> rfl
        | inr => rfl
      rw [BookBasis.archive,eq]
      exact one_archive105 d
  obtain ⟨o,c⟩ := unpack _ _ _ _ _ _ _ _ _ _ _ h
  refine ⟨o,(limited _ _ _ d.amount
    (report_rigid d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms d.rows o)
    (cap105 d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows o)).mp c,?_⟩
  intro j e
  exact (silent d.p d.out d.a d.b d.other d.cut d.day d.amount d.terms r d.rows o j xs).mp
    (separation105 _ _ _ _ _ _ _ _ _ _ _ o c xs ys gap j e)

open BookFill.ChargeTests
theorem actual105 (n : Int) (hn : 0 ≤ n ∧ n ≤ 30) :
    separated (instanceAtDate n hn false) [] [later] := by
  apply separate
  exact (by decide : 0 < 500)

end Obligations.Audit.BookCoupled
