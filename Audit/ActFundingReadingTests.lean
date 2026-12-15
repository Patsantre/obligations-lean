import Audit.ActFundingReading
import Audit.ActFundingAuditTests

namespace Obligations.Audit.ActFundingTests
open Consistency Composition ActPaymentModel ActFunding ArchiveChangeTests ArchiveCalendar
open CourtArchiveRealization Damages
open ArchiveDecisionTests (early later)

def mixed : Files String String Bool Unit :=
  ⟨fun i => if i then ArchiveDecisionTests.tiny .keepMinimum else src false,
    fun _ => [],fun i _ => if i then early else later⟩

def partialWire : Transfer := {wire with parts := [⟨0,row false⟩]}

def run (r : Penalty.MinimumUnitReading) : Review String String Bool Unit :=
  ⟨mixed,⟨4,0⟩,⟨4,0⟩,r⟩

theorem admissible (r : Penalty.MinimumUnitReading) :
    (uniform route [partialWire] Unit).admissible (run r) := by
  apply (uniform_audit _ _ _ both [()] (by intro i; cases i <;> simp [both])
    (by intro t; simp)).mp
  cases r <;> rfl

theorem preserved :
    ∃ out, Witness (uniform route [partialWire] Unit) (run .bookGap) out ∧
      (out true).2 () = none ∧ funded route (applyReading (run .bookGap)) [partialWire] false () = 6 := by
  obtain ⟨out,w⟩ := uniform_joint _ _ _ (admissible .bookGap)
  exact ⟨out,w,(book _ _ _ true () (admissible .bookGap) out w rfl ⟨rfl,rfl⟩).2.1,rfl⟩

theorem alternate :
    ∃ out, Witness (uniform route [partialWire] Unit) (run .keepMinimum) out ∧
      (result (applyReading (run .keepMinimum)) true () out).choice = some 1 ∧
      ((out true).2 ()).isSome := by
  obtain ⟨out,w⟩ := uniform_joint _ _ _ (admissible .keepMinimum)
  exact ⟨out,w,reconstruction _ _ _ true () out w rfl ⟨rfl,rfl⟩⟩

theorem disjoint (out : Answers String Bool Unit)
    (w : Witness (uniform route [partialWire] Unit) (run .bookGap) out) :
    ¬Witness (uniform route [partialWire] Unit) (run .keepMinimum) out := by
  intro alt
  have n := (book _ _ _ true () (admissible .bookGap) out w rfl ⟨rfl,rfl⟩).2.1
  have s := (reconstruction _ _ _ true () out alt rfl ⟨rfl,rfl⟩).2
  rw [n] at s
  contradiction

end Obligations.Audit.ActFundingTests
