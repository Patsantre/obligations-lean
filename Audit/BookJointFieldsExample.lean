import Audit.BookJointFieldsExact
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

open BookJointAmounts BookJointChoice SuretyConsistency
variable {A J H S E : Type} [DecidableEq A]

open BookFill.ChargeTests
variable (n : Int) (hn : 0 ≤ n ∧ n ≤ 30)
local notation "Small" => instanceAtDate n hn false

theorem five105 (u : Extras Small) (att : attainable Small (byDocket Small) u)
    (v : Nat) (lo : 400 ≤ v) (hi : v ≤ 500) :
    shows Small u [(BookGround.one,v),(BookGround.two,v),(BookGround.three,v),
      ([],0),([ChargeTests.later],500)] := by
  obtain ⟨m,ok,a,b,c⟩ := BookGround.realize n hn v lo hi
  have hit (xs) : BookGround.reachable Small xs (m xs) := by
    obtain ⟨w,h,e⟩ := ok
    exact ⟨w,h,e xs⟩
  have empty := (BookGround.choices105 n hn (m [])).2.2.2.mp (hit [])
  have late := (BookGround.choices105 n hn (m [ChargeTests.later])).2.1.mp (hit _)
  apply exhibit Small u att m ok
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact empty
  exact late

end Obligations.Audit.BookJointFields
