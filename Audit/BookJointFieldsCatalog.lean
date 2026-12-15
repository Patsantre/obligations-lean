import Audit.BookJointFieldsProduct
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

theorem finiteExtras :
    ∃ us : List (Extras d), ∀ u, u ∈ us ↔ attainable d mark u := by
  by_cases live : ∃ w, Sol w
  · obtain ⟨base,yes⟩ := live
    have opts := bounded R PlanD mark r ScopeD (active105 d) d.good.1
    letI : DecidableEq (Req) := Classical.typeDecidableEq _
    obtain ⟨fs,cover⟩ := patterns (fun q => (opts q).choose)
      (view R PlanD mark r ScopeD base) (sample d [])
    let fitsPattern := fun f (w : FullW) => Sol w ∧
      agrees (sample d []) (view R PlanD mark r ScopeD w) f
    let representative := fun f => @dite (FullW) (∃ w, fitsPattern f w)
      (Classical.propDecidable _) (fun h => h.choose) (fun _ => base)
    have good (f) : Sol (representative f) := by
      simp only [representative]
      split
      · next h => exact h.choose_spec.1
      exact yes
    refine ⟨fs.map (fun f => extras d mark (representative f)),fun u => ?_⟩
    constructor
    · intro m
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
      exact ⟨_,good f,rfl⟩
    rintro ⟨w,ok,rfl⟩
    obtain ⟨f,m,matchW⟩ := cover (view R PlanD mark r ScopeD w)
      (fun q => (opts q).choose_spec w ok)
    have h : ∃ y, fitsPattern f y := ⟨w,ok,matchW⟩
    have fit : fitsPattern f (representative f) := by
      simp only [representative,dif_pos h]
      exact h.choose_spec
    refine List.mem_map.mpr ⟨f,m,funext fun j => ?_⟩
    exact agreeAt R PlanD mark r ScopeD (active105 d) _ _ _
      (oneHistory d mark (.inr j) []) _ _ fit.1 ok
      (fun i b => (fit.2 i b).trans (matchW i b).symm)
  exact ⟨[],fun u => ⟨by simp,fun ⟨w,h,_⟩ => False.elim (live ⟨w,h⟩)⟩⟩

end Obligations.Audit.BookJointFields
