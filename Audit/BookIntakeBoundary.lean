import Audit.BookIntakeAllWorlds
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] {r : Profile}

open Examples
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem witnesses :
    ∃ ws : Nat × Bool → World String Nat sarbash,
      ∀ i, (ws i).inputForm = paperwork i ∧ (ws i).packet = series i ∧ (ws i).held = true := by
  have data := ((characterization _ _ _).mp infinite105).1
  let ws (i : Nat × Bool) : World String Nat sarbash :=
    ⟨paperwork i,true,series i,(data i).choose,(data i).choose_spec.choose,
      originals i,(data i).choose_spec.choose_spec⟩
  exact ⟨ws,fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem unrestricted_fails : ¬World.jointly (fun w : World String Nat sarbash => w) := by
  intro h
  obtain ⟨ws,hw⟩ := witnesses
  apply freeze_fails
  apply (characterization _ _ _).mpr
  refine ⟨((characterization _ _ _).mp infinite105).1,?_⟩
  intro i j
  have compatible := (World.exact _).mp h (ws i) (ws j)
  change Catalog.compatibleRows (ws i).facts (ws j).facts at compatible
  simp only [World.facts,(hw i).2.1,(hw i).2.2,(hw j).2.1,(hw j).2.2] at compatible
  exact compatible

theorem no_unrestricted_register :
    ¬∃ k : Register, ∀ w : World String Nat sarbash, recordedBy k w.facts := by
  rintro ⟨k,h⟩
  exact unrestricted_fails ((World.exact _).mpr (fun i j => together (h i) (h j)))

end Desk
end Obligations.Audit.BookFill.Intake
