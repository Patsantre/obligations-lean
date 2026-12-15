import Audit.BookJointFieldsSnapshot
namespace Obligations.Audit.BookJointFields
open BookFill BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "AssessD" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)

open BookCoherence
local notation "PlanD" => BookColumns.plan R W
local notation "ScopeD" => histories d.cut d.day

variable {T : Type} (mark : Assessment (Lawsuits Id Party) Unit → (BookSuretyPayment.Key ⊕ d.X) → T)
local notation "Upper" => fun xs => hi d.amount (summaryOf d.out d.cut d.day xs)
local notation "B" => stamp d.cut d.day

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
local notation "Sol" => BookGround.fits R PlanD mark r ScopeD
local notation "KeyD" => BookSuretyPayment.Key ⊕ d.X
local notation "Req" => Subtype (@histories Id Party d.cut d.day) × (Paragraph × Unit)
local notation "FullW" => World R PlanD T

theorem accounted (w : FullW) (ok : Sol w) (xs : Lawsuits Id Party) :
    ∃ n, (L) xs ≤ n ∧ n ≤ (Upper) xs ∧
      ∀ k : BookSuretyPayment.Key,
        w ⟨.inl (.inl k),mark (B xs) (.inl k)⟩ = record d.p d.a d.b d.other n k := by
  let y := BookGround.result R PlanD mark r w (B xs)
  have good : Witness (planOf d).model ((planOf d).view xs) y :=
    (BookGround.registry_exact R PlanD mark r ScopeD w (B xs)).mpr (ok (B xs) rfl)
  have box := ((planOf d).projection xs ((planOf d).ledger y)).mp ⟨y,good,rfl⟩
  obtain ⟨n,⟨lo,hi⟩,eq⟩ := (balance_box d.p d.a d.b d.other ((L) xs) ((Upper) xs) _).mpr box
  exact ⟨n,lo,hi,fun k => congrFun eq k⟩

theorem published (w : FullW) (ok : Sol w) (xs : Lawsuits Id Party)
    (k : BookSuretyPayment.Key) :
    snapshot d mark w xs (.inl k) = some (w ⟨.inl (.inl k),mark (B xs) (.inl k)⟩) := by
  have yes : ∀ y, Sol y → (y ⟨.inl (.inl k),mark (B xs) (.inl k)⟩ : Option Nat) ≠ none := by
    intro y good
    obtain ⟨n,_,_,eq⟩ := accounted d mark y good xs
    rw [eq k]
    cases k <;> simp [record]
  obtain ⟨v,e,_⟩ := (BookGround.from_sources R PlanD mark r ScopeD (.inl k)
    (mark (B xs) (.inl k)) (fun x => x ≠ none) ⟨none,fun bad => bad rfl⟩).mp yes w ok
  have a := BookGround.reports_value _ _ _ _ _ _ ok _ _ _ ((BookGround.publish_exact _ _ _ _ _ _ ok _ _ _).mp e)
  rw [a]
  exact e

end Obligations.Audit.BookJointFields
