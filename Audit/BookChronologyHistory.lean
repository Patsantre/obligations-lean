import Audit.BookChronologyVerdict
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)

open Paragraphs RegistryIdentity BookReadings
variable (a b : Nat) (cut : Moment) (day amount : Nat)

abbrev Lawsuits (Id Party : Type) := List (Filing Id Party)

def summaryOf (xs : Lawsuits Id Party) :=
  ((scan out.file cut day xs ⟨0,0,0⟩).toOption).getD ⟨0,0,0⟩

theorem summary_ok (xs : Lawsuits Id Party) :
    let t := summaryOf out cut day xs
    scan out.file cut day xs ⟨0,0,0⟩ = .ok t ∧ t.2.1 ≤ t.2.2 := by
  obtain ⟨t,h,g⟩ := scanned out.file cut day xs ⟨0,0,0⟩ (Nat.le_refl _)
  simp only [summaryOf,h,Except.toOption,Option.getD]
  exact ⟨trivial,g⟩

abbrev base := stages p out a b cut day amount ⟨0,0,0⟩

def docket (xs : Lawsuits Id Party) := evidence cut day amount (summaryOf out cut day xs)

def stamp (xs : Lawsuits Id Party) : Assessment (Lawsuits Id Party) Unit :=
  ⟨xs,cut,⟨day,cut.withinDay⟩,()⟩

section
local notation "s₀" => base p out a b cut day amount

def live : Plan (refs s₀) (Lawsuits Id Party) Field (fun _ => Option Nat) where
  args := (plan s₀).args
  terms := (plan s₀).terms
  active _ _ := true
  write := (plan s₀).write
  facts := by
    intro k xs
    by_cases h : k = index (refs s₀) true
    · subst k
      exact (docket out cut day amount xs).history
    exact (plan s₀).facts k ()

local notation "L" => live p out a b cut day amount

theorem recorded (xs : Lawsuits Id Party) (r : Profile) :
    inputs (refs s₀) (data _ L) (assess (stamp cut day xs) r) (index (refs s₀) false) =
      pair p a b ∧
    inputs (refs s₀) (data _ L) (assess (stamp cut day xs) r) (index (refs s₀) true) =
      docket out cut day amount xs := by
  have ne : index (refs s₀) false ≠ index (refs s₀) true := by
    intro e
    have bad : (10 : Nat) = 11 := congrArg (fun u => (number (refs s₀) u).2.val) e
    contradiction
  constructor
  · simp only [inputs,data,live,dif_neg ne]
    rfl
  · simp only [inputs,data,live,dif_pos rfl]
    rfl

end
end Obligations.Audit.BookChronology
