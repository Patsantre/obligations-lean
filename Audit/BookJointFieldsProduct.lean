import Audit.BookJointFieldsExtra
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

def assemble (u : Extras d) (n : Nat) : Snapshot d
  | .inl k => some (record d.p d.a d.b d.other n k)
  | .inr j => u j

def attainable (u : Extras d) := ∃ w, Sol w ∧ extras d mark w = u

theorem projection (w : FullW) (ok : Sol w) :
    ∃ m, BookGround.printed d mark m ∧
      ∀ xs, snapshot d mark w xs = assemble d (extras d mark w) (m xs) := by
  obtain ⟨m,_,h⟩ := BookGround.read d mark w ok
  refine ⟨m,⟨w,ok,h⟩,fun xs => ?_⟩
  obtain ⟨n,_,_,eq⟩ := accounted d mark w ok xs
  have same : n = m xs := by
    have e := published d mark w ok xs .surviving
    rw [eq] at e
    exact Option.some.inj (Option.some.inj (e.symm.trans (h xs)))
  rw [← same]
  funext k
  cases k with
  | inl k => exact (published d mark w ok xs k).trans (congrArg some (eq k))
  | inr j => exact extrasEqual d mark w w ok ok (fun _ _ _ => rfl) xs j

theorem product105 (u : Extras d) (m : Lawsuits Id Party → Nat) :
    (∃ w, Sol w ∧ ∀ xs, snapshot d mark w xs = assemble d u (m xs)) ↔
      attainable d mark u ∧ BookGround.printed d mark m := by
  constructor
  · rintro ⟨w,ok,h⟩
    exact ⟨⟨w,ok,funext fun j => congrFun (h []) (.inr j)⟩,
      w,ok,fun xs => congrFun (h xs) (.inl .surviving)⟩
  rintro ⟨⟨w,ok,rfl⟩,y,yes,h⟩
  have valid := mixed d mark w y ok yes
  obtain ⟨n,_,eq⟩ := projection d mark (mix d w y) valid
  refine ⟨_,valid,fun xs => ?_⟩
  have ex : extras d mark (mix d w y) = extras d mark w :=
    funext fun j => extrasEqual d mark _ _ valid ok (mixPick d mark w y) [] j
  have same : n xs = m xs := by
    have e := congrFun (eq xs) (.inl .surviving)
    have a := published d mark (mix d w y) valid xs .surviving
    have b := published d mark y yes xs .surviving
    exact Option.some.inj (Option.some.inj (e.symm.trans (a.trans (b.symm.trans (h xs)))))
  rw [eq,ex,same]

end Obligations.Audit.BookJointFields
