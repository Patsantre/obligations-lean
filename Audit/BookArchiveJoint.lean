import Audit.BookArchiveTrial
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
variable (a : Archive P) (reqs : I → Request P B) (profile : Profile)
variable (ok : ∀ i, (load a (reqs i) profile).isSome = true)
local notation "entry" => fun i => recover a (reqs i) profile (ok i)
noncomputable def originals (i : I) := ((entry) i).file.start
local notation "S" => originals a reqs profile ok

theorem supported (i : I) : FromArchive a (S i) := ((entry) i).read

theorem agreed : Events.joint S ↔
    ∀ i j, courtKey (S i) = courtKey (S j) → (S i).penalty = (S j).penalty := by
  constructor
  · intro test i j e
    have facts := Events.facts a.journal (books S) (fun i => (supported a reqs profile ok i).payment)
    unfold Events.joint at test
    rw [filings_exact _ _ facts] at test
    have h := (records_exact _ facts (same_bank a S (supported a reqs profile ok))).mp test
    apply h.1 i j
    refine ⟨e,?_⟩
    change Versions.courtFacts (S i) = Versions.courtFacts (S j)
    have anchor (k) : Versions.anchored (S k) := ((entry) k).file.matched.anchor
    rw [anchor i,anchor j,same_court a S (supported a reqs profile ok) i j e]
  intro agree
  exact (archive_exact a S (supported a reqs profile ok)).mpr
    (fun i j h _ => agree i j h.1)

noncomputable def trials (i : I) := ((entry) i).trial
variable (policy : Policy P)
local notation "D" => fun i => Universal.before policy (trials a reqs profile ok i)
local notation "C" => Universal.collection D
local notation "H" => historiesFrom C
local notation "M" => simultaneous105 C (links C) H (ties (Universal.sources D))

theorem all105 (u : Assessment (Point H → Lawsuits String P) Profile) (h : (M).admissible u) :
    Witness M u (Universal.restrict D H) :=
  Universal.trial_witness policy (trials a reqs profile ok) u h

theorem consistent : JointlyRealizable M :=
  fun u h => ⟨_,all105 a reqs profile ok policy u h⟩

end Obligations.Audit.BookFill.ArchiveIntake
