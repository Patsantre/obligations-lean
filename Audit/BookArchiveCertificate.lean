import Audit.BookArchiveChoose
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable (a : Archive P) (reqs : I → Request P B) (locked : I → Bool) (ids : List I)
local notation "f" => select a reqs sarbash locked ids
variable (ok : ∀ i, (load a (reqs i) sarbash).isSome = true)
local notation "T" => trials a reqs sarbash ok
local notation "D" => fun i => Universal.before f (T i)
local notation "C" => Universal.collection D
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (Universal.sources D))

def certificate :=
  (∀ i, locked i = true → applyPolicy T f i = originals a reqs sarbash ok i) ∧
  (∃ u, (M).admissible u) ∧
  ∃ z, ∀ u, (M).admissible u → Witness M u z ∧ ∀ k : Point H, ∀ q : Paragraphs.Paragraph,
      Sales.Timed.accepted (query ((C) k.2) (u.history k) q) (reply ((C) k.2) (z k) q) ∧
      ((∃ c, (M).gap u ⟨k,⟨(q,()),c⟩⟩) ↔ Universal.hasGap (query ((C) k.2) (u.history k) q))

theorem sarbash105 (cover : ∀ i, i ∈ ids) :
    validate a reqs sarbash locked ids = true ↔ ∃ h, certificate a reqs locked ids h := by
  constructor
  · intro test
    obtain ⟨h,s⟩ := (computed _ _ _ _ _ cover f).mp test
    refine ⟨h,fun i e => keep _ _ _ h f i (s i e),?_,_,withGaps _ _ _ h f⟩
    exact ⟨⟨_,⟨0,0⟩,⟨0,0⟩,sarbash⟩,rfl,rfl⟩
  rintro ⟨h,s,_⟩
  exact selected _ _ _ _ _ cover f ⟨h,s⟩

theorem fixed105 (cover : ∀ i, i ∈ ids) :
    validate a reqs sarbash (fun _ => true) ids = true ↔ batch a reqs sarbash ids = true := by
  rw [lock105 _ _ _ _ _ cover,batch105 _ _ _ _ cover]
  constructor
  · rintro ⟨w,h,e⟩
    exact ⟨h,(preserve_exact _ _ _ h).mpr ⟨w,funext (fun i => e i rfl)⟩⟩
  rintro ⟨h,g⟩
  obtain ⟨w,e⟩ := (preserve_exact _ _ _ h).mp g
  exact ⟨w,h,fun i _ => congrFun e i⟩

theorem open105 (cover : ∀ i, i ∈ ids) :
    validate a reqs sarbash (fun _ => false) ids = true ↔
      ∀ i, (load a (reqs i) sarbash).isSome = true := by
  rw [lock105 _ _ _ _ _ cover]
  constructor
  · exact fun ⟨_,h,_⟩ => h
  exact fun h => ⟨fun _ => none,h,fun _ e => by contradiction⟩

end Obligations.Audit.BookFill.ArchiveIntake
