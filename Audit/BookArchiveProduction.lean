import Audit.BookArchiveImage
import Audit.BookTraceUpdate
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
theorem representableSource (s : Source P r) :
    Produced B s ↔ ∃ (a : Archive P) (req : Request P B) (d : Input a req r), d.file.start = s := by
  rw [direct_exact]
  constructor
  · rintro ⟨form,t,rfl⟩
    obtain ⟨d,h⟩ := (input_exact ..).mp (roundTrip t)
    exact ⟨_,_,d,sourceFixed t _ _ d h⟩
  rintro ⟨a,req,d,rfl⟩
  exact ⟨_,d.file,rfl⟩

open Versions
def reissued (Bank : Type) [DecidableEq Bank] (s t : Source P r) :=
  ∃ (a : Archive P) (req : Request P Bank) (d : Input a req r),
    d.file.start = s ∧ d.file.generated t ∧ FromArchive a s ∧ FromArchive a t ∧ Produced Bank t

theorem reissueAllowed (s : Source P r) (h : Produced B s) (x : Option Nat)
    (ok : BookSanctions.allowed s.court x) :
    ∃ t, reissued B s t ∧ Preserved s t ∧ t.penalty = x ∧
      (t.penalty = s.penalty → t = s) := by
  obtain ⟨a,req,d,rfl⟩ := (representableSource s).mp h
  obtain ⟨t,g,frame,val,eq⟩ := d.file.choose_exact x ok
  refine ⟨t,⟨a,req,d,rfl,g,d.read,?_⟩,frame,val,eq⟩
  obtain ⟨y,p,rfl⟩ := g
  exact ⟨d.updated y p,atChoiceDirect d.file y p⟩


end Obligations.Audit.BookFill.ArchiveIntake
