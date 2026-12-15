import Audit.BookJointFieldsArchive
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

abbrev Snapshot := ∀ k : KeyD, Option (Value d.V k)

noncomputable def snapshot (w : FullW) (xs : Lawsuits Id Party) :=
  fun k => BookGround.publish R PlanD mark r ScopeD w k (mark (B xs) k)

theorem snapshotRead (xs : Lawsuits Id Party) :
    localRead R PlanD mark r ScopeD (fun w => snapshot d mark w xs) := by
  intro w ok
  refine ⟨sample d xs,fun y good eq => funext fun k => ?_⟩
  exact agreeAt R PlanD mark r ScopeD (active105 d) _ _ _ (oneHistory d mark k xs)
    w y ok good eq

theorem anyField (k : KeyD) (t : T) :
    localRead R PlanD mark r ScopeD (fun w => BookGround.publish R PlanD mark r ScopeD w k t) := by
  obtain ⟨xs,h⟩ := readers105 d mark k t
  exact fun w ok => ⟨_,fun y good => agreeAt R PlanD mark r ScopeD (active105 d)
    _ _ (sample d xs) h w y ok good⟩

theorem inactive (k : KeyD) (t : T) (absent : ∀ xs, mark (B xs) k ≠ t)
    (w : FullW) (ok : Sol w) :
    BookGround.publish R PlanD mark r ScopeD w k t = none := by
  cases h : BookGround.publish R PlanD mark r ScopeD w k t with
  | none => rfl
  | some v =>
    obtain ⟨b,hb,eq,_⟩ := (BookGround.publish_exact _ _ _ _ _ _ ok _ _ _).mp h
    have e : b = B b.history := hb
    rw [e] at eq
    exact False.elim (absent _ eq)

variable {J A : Type} [DecidableEq A]
  (source : J → List (Lawsuits Id Party))
  (rule : J → List (Snapshot d) → List (Content A))

noncomputable def demand (j : J) (w : FullW) :=
  rule j ((source j).map (snapshot d mark w))

theorem demandRead (j : J) :
    localRead R PlanD mark r ScopeD (demand d mark source rule j) := by
  intro w ok
  obtain ⟨xs,g⟩ := readList R PlanD mark r ScopeD (fun xs y => snapshot d mark y xs)
    (snapshotRead d mark) (source j) w ok
  exact ⟨xs,fun y good eq => congrArg (rule j) (g y good eq)⟩

theorem fields105 :
    compatible R PlanD mark r ScopeD (demand d mark source rule) ↔
      ∀ js, ∃ w, Sol w ∧ passes R PlanD (demand d mark source rule) js w :=
  conduct R PlanD mark r ScopeD (active105 d) d.good.1 _ (demandRead d mark source rule)

theorem conflict105 :
    ¬ compatible R PlanD mark r ScopeD (demand d mark source rule) ↔
      ∃ js, ∀ w, Sol w →
        BookJointChoice.solve (List.map (fun j => demand d mark source rule j w) js) = [] :=
  failure R PlanD mark r ScopeD (active105 d) d.good.1 _ (demandRead d mark source rule)

end Obligations.Audit.BookJointFields
