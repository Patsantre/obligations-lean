import Audit.BookIntakeFormTests
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
variable {Bank I : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

open Versions
variable (z : Form Party Bank) (held : Bool) (r : Profile)

def summarize : Option Catalog.Row :=
  match readForm z with
  | none => none
  | some d =>
    match decode d with
    | none => none
    | some p =>
      if p.q.reading = r ∧ passes p = true then some (row p held) else none

def fits (p : Packet Party Bank) :=
  describes z (strip p) ∧ ∃ v, ∃ s : Origin.Source Party r, Matches p v s

theorem summary_exact (x : Catalog.Row) :
    summarize z held r = some x ↔ ∃ p, fits z r p ∧ row p held = x := by
  constructor
  · unfold summarize
    cases a : readForm z with
    | none => simp
    | some d =>
      have link := (read_exact _ _).mp a
      simp only
      cases b : decode d with
      | none => simp
      | some p =>
        have same := (decode_exact _ _).mp b
        subst d
        simp only
        split
        · rename_i h
          intro e
          exact ⟨p,⟨link,(admission p ⟨link.2.2⟩ h.1).mp h.2⟩,Option.some.inj e⟩
        intro e
        contradiction
  rintro ⟨p,⟨link,v,s,m⟩,rfl⟩
  have profile : p.q.reading = r := by rw [← m.court]; exact s.reading
  have pass := (admission p ⟨link.2.2⟩ profile).mpr ⟨v,s,m⟩
  simp [summarize,(read_exact _ _).mpr link,decode_strip,profile,pass]

end Desk
end Obligations.Audit.BookFill.Intake
