import Audit.BookJointFieldsScan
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

variable (source : J → List (Lawsuits Id Party))
  (rule : J → List (Snapshot d) → List (Content A))

theorem decideAll (js : List J) (all : ∀ j, j ∈ js) :
    ∃ us : List (Extras d), us ≠ [] ∧
      (∀ u, u ∈ us ↔ attainable d (byDocket d) u) ∧
      (scan us (bounds d) source (assemble d) rule js = true ↔
       compatible R PlanD (byDocket d) r ScopeD (demand d (byDocket d) source rule)) := by
  obtain ⟨us,catalog⟩ := finiteExtras d (byDocket d)
  obtain ⟨base,good⟩ := (one_archive105 d).2
  have mem := (catalog _).mpr ⟨base,good,rfl⟩
  refine ⟨us,?_,catalog,?_⟩
  · intro e
    rw [e] at mem
    cases mem
  constructor
  · intro test
    obtain ⟨w,ok,yes⟩ := (finiteScan d us source rule catalog js).mp test
    obtain ⟨z,h⟩ := (successful _).mp yes
    exact ⟨w,ok,z,fun j => h _ (List.mem_map.mpr ⟨j,all j,rfl⟩)⟩
  exact fun h => (scan105 d us source rule catalog).mp h js

def shows (u : Extras d) (pairs : List (Lawsuits Id Party × Nat)) :=
  ∃ w, BookGround.fits R PlanD (byDocket d) r ScopeD w ∧
    ∀ q ∈ pairs, snapshot d (byDocket d) w q.1 = assemble d u q.2

theorem exhibit (u : Extras d) (att : attainable d (byDocket d) u)
    (m) (ok : BookGround.printed d (byDocket d) m) (pairs)
    (hit : ∀ q ∈ pairs, m q.1 = q.2) : shows d u pairs := by
  obtain ⟨w,h,eq⟩ := (product105 d (byDocket d) u m).mpr ⟨att,ok⟩
  exact ⟨w,h,fun q b => by rw [eq,hit q b]⟩

end Obligations.Audit.BookJointFields
