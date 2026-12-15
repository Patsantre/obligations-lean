import Audit.BookVersionsCatalogRow
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment
namespace Catalog
variable {D : Type _} (src : D → Source P r) (lock : D → Prop)

inductive Clash where
  | award (left right : Option Nat)
  | bank (left right : Int)
  deriving DecidableEq, Repr

def mismatch (x y : Row) : Option Clash :=
  match x.award, y.award with
  | some a, some b =>
    if x.hearing = y.hearing ∧ a ≠ b then some (.award a b) else money x y
  | _,_ => money x y
where
  money (x y : Row) :=
    match x.amount,y.amount with
    | some a,some b => if x.loss = y.loss ∧ a ≠ b then some (.bank a b) else none
    | _,_ => none

def evidence (x y : Row) : Clash → Prop
  | .award a b => x.hearing = y.hearing ∧ x.award = some a ∧ y.award = some b ∧ a ≠ b
  | .bank a b => x.loss = y.loss ∧ x.amount = some a ∧ y.amount = some b ∧ a ≠ b

def sameWhenKnown {X : Type} (x y : Option X) := ∀ a b, x = some a → y = some b → a = b

def compatibleRows (x y : Row) :=
  (x.hearing = y.hearing → sameWhenKnown x.award y.award) ∧
  (x.loss = y.loss → sameWhenKnown x.amount y.amount)

theorem mismatch_spec (x y : Row) :
    match mismatch x y with
    | none => compatibleRows x y
    | some c => evidence x y c := by
  have bank :
      match mismatch.money x y with
      | none => x.loss = y.loss → sameWhenKnown x.amount y.amount
      | some c => evidence x y c := by
    unfold mismatch.money
    cases e : x.amount <;> cases f : y.amount
    · simp [sameWhenKnown]
    · simp [sameWhenKnown]
    · simp [sameWhenKnown]
    rename_i a b
    by_cases h : x.loss = y.loss ∧ a ≠ b
    · simp only [if_pos h]
      exact ⟨h.1,e,f,h.2⟩
    simp only [if_neg h]
    simp [sameWhenKnown]
    exact fun eq => Classical.byContradiction (fun n => h ⟨eq,n⟩)
  have finish (ok : x.hearing = y.hearing → sameWhenKnown x.award y.award) :
      match mismatch.money x y with
      | none => compatibleRows x y
      | some c => evidence x y c := by
    cases e : mismatch.money x y <;> rw [e] at bank
    · exact ⟨ok,bank⟩
    exact bank
  unfold mismatch
  cases e : x.award <;> cases f : y.award
  · exact finish (by simp [e,f,sameWhenKnown])
  · exact finish (by simp [e,f,sameWhenKnown])
  · exact finish (by simp [e,f,sameWhenKnown])
  rename_i a b
  by_cases h : x.hearing = y.hearing ∧ a ≠ b
  · simp only [if_pos h]
    exact ⟨h.1,e,f,h.2⟩
  simp only [if_neg h]
  apply finish
  simp [sameWhenKnown,e,f]
  exact fun eq => Classical.byContradiction (fun n => h ⟨eq,n⟩)

end Catalog

end Obligations.Audit.BookFill.Versions
