import Audit.ActPaymentClaims
import Audit.ActPaymentTests

namespace Obligations.Audit.ActPaymentModelTests
open Consistency Composition ActPaymentModel ArchiveChangeTests ArchiveCalendar
open ArchiveChangeReview (Member claims)

def exampleCase (ts : List CourtArchiveRealization.Detail) : Case String String Unit (Member ts) :=
  ⟨⟨fun _ => base,fun _ => events,fun _ => ArchiveChangeReview.dates ts⟩,⟨4,0⟩,⟨7,0⟩,()⟩

theorem accepted :
    valid (exampleCase sample) ∧
    ∃ out, Witness (model String String Unit (Member sample)) (exampleCase sample) out ∧
      matchesAll (exampleCase sample) (fun _ => claims sample) out := by
  have ok : valid (exampleCase sample) := by
    refine ⟨rfl,fun _ => ⟨((ArchiveChangeReview.consistent_iff ..).mp audit_cases.1).1,?_⟩⟩
    rintro ⟨u,h⟩
    simp [sample] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨ok,(ActPaymentModel.exact _ ok _).mpr (fun _ => realizable)⟩

def bad := [after 1 21,after 2 22]

theorem rejected :
    valid (exampleCase bad) ∧
    (∃ out, Witness (model String String Unit (Member bad)) (exampleCase bad) out) ∧
    ¬∃ out, Witness (model String String Unit (Member bad)) (exampleCase bad) out ∧
      matchesAll (exampleCase bad) (fun _ => claims bad) out := by
  have ok : valid (exampleCase bad) := by
    refine ⟨rfl,fun _ => ⟨((ArchiveChangeReview.conflict_iff ..).mp audit_cases.2.2.2.2.2.1).1,?_⟩⟩
    rintro ⟨u,h⟩
    simp [bad] at h
    rcases h with rfl|rfl <;> exact ⟨rfl,rfl⟩
  exact ⟨ok,ActPaymentModel.joint _ ok,fun h =>
    incompatible (((ActPaymentModel.exact _ ok _).mp h) ())⟩

def openCase : Case String String Unit Unit :=
  ⟨⟨fun _ => ArchiveDecisionTests.tiny .bookGap,fun _ => [],fun _ _ => ArchiveDecisionTests.early⟩,
    ⟨2,0⟩,⟨2,0⟩,()⟩

theorem gap :
    ∃ out, Witness (model String String Unit Unit) openCase out ∧
      (out ()).2 () = none := by
  have ok : valid openCase := by
    have h := (ArchiveChangeReview.unresolved_iff ..).mp audit_cases.2.2.2.2.2.2.2
    exact ⟨rfl,fun _ => ⟨⟨rfl,rfl,fun _ => h.1.2.2 ⟨_,.head _⟩⟩,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨out,w⟩ := ActPaymentModel.joint openCase ok
  exact ⟨out,w,(missing openCase ok out w () () trivial).2.1⟩

end Obligations.Audit.ActPaymentModelTests
