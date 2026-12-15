import Audit.BookArchiveLoad
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

variable {a : Archive P} {req : Request P B}
namespace Input
variable (d : Input a req r)

theorem read : FromArchive a d.file.start :=
  origin _ _ _ _ _ d.found d.file.original d.backed d.file.matched

theorem updated (x : Option Nat) (h : BookSanctions.allowed d.file.packet.q x) :
    FromArchive a (d.file.atChoice x h) := by
  have eq := (d.file.updated x h).1
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Events.recorded,eq.payments,eq.date,eq.day,eq.posted]
    exact d.read.payment
  · rw [eq.bank]; exact d.read.bank
  · unfold courtKey
    rw [eq.court]
    exact d.read.court
  rw [eq.bank,eq.observed]
  exact d.read.observed

noncomputable def trial : Trial a r :=
  ⟨d.file.packet.q,d.file.data.input.2.1,d.file.atChoice,
    fun x h => (d.file.updated x h).1.court.trans d.file.matched.court,
    fun x h => (d.file.updated x h).2,d.updated⟩

theorem unique (e : Input a req r) : d = e := by
  have eq := Option.some.inj (((expand_exact ..).mpr d.found).symm.trans
    ((expand_exact ..).mpr e.found))
  cases d
  cases e
  simp only at eq
  cases eq
  congr 1
  apply OriginTrace.unique_file

end Input

variable (a : Archive P) (req : Request P B) (profile : Profile)
theorem accepted_exact : (load a req profile).isSome = true ↔ Nonempty (Input a req profile) := by
  constructor
  · intro h
    cases e : load a req profile with
    | none => simp [e] at h
    | some p =>
      obtain ⟨d,_⟩ := (input_exact ..).mp e
      exact ⟨d⟩
  rintro ⟨d⟩
  rw [(input_exact a req profile d.file.packet).mpr ⟨d,rfl⟩]
  rfl

noncomputable def recover (h : (load a req profile).isSome = true) : Input a req profile :=
  Classical.choice ((accepted_exact ..).mp h)

end Obligations.Audit.BookFill.ArchiveIntake
