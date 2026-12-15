import Audit.BookFillGuarantee
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open IndependentGuarantee
open IndependentGuarantee.GuarantorLiability (Award Interest)
open GuaranteeResponse
variable {Party : Type} [DecidableEq Party]
variable (l : BookBank.Ledger Party) (candidate : Party) (rates : Interest) (award : Award String Party)
variable (ex : Examination.Report String Party) (pause : Suspension String)
open BookBank hiding terms
local notation "G" => guarantee Party
local notation "H" => guaranteeSource l candidate ex pause
variable (t : BookReadings.Terms) (r : Profile)

def resumed :=
  phase l (resume l) = .ok (some ⟨ex,some pause,.payAfterHold (bankRight l)⟩)

def gValues (transfer : (G).answer .assign) : (G).values
  | .call => (some (limit l),.ok (duty l true))
  | .revision => (some (BookBank.terms l),some (BookBank.terms l))
  | .assign => transfer
  | .release => some (issue l)
  | .packet => (.ok (.complete (sent l) (arrived l)),review l)
  | .hold => .payAfterHold (bankRight l)
  | .ending => ((BookBank.position l).guarantee.newDemands,(BookBank.position l).guarantee.first)
  | .cover => (parts l,borne l)

theorem guarantee_read (checked : inspected l candidate rates award)
    (clause : t.clause = .prohibited) (recorded : resumed l ex pause) :
    (G).valid t r H ∧ ∃ transfer : (G).answer .assign,
      transfer ≠ .ok .transferred ∧ (G).solved t r H (gValues l transfer) := by
  obtain ⟨ev,_,demand,_,_,⟨report,susp,read,valid,action⟩,_⟩ := id checked
  unfold resumed at recorded
  rw [recorded] at read
  cases read
  obtain ⟨release,revision,⟨transfer,assign,blocked⟩,packet⟩ := events_read l candidate ev
  have assignEq : (G).request t r H .assign = assignmentCase l candidate := by
    change (⟨_,_,_,t.clause⟩ : Assessment (IndependentGuaranteeConsistency.Assignment.File String Party)
      AssignmentClause) = _
    rw [clause]
    rfl
  constructor
  · intro i
    cases i
    · change (cut l).before (cut l) = false
      simp [Moment.before]
    · change (cut l).before (cut l) = false
      simp [Moment.before]
    · rw [assignEq]
      exact ev.2.2.1
    · rfl
    · exact ev.2.2.2
    · exact valid
    · trivial
    · trivial
  refine ⟨transfer,blocked,?_⟩
  intro i
  cases i
  · exact demand_read l true (demand true)
  · exact revision
  · rw [assignEq]
    exact assign
  · exact release
  · exact packet
  · obtain ⟨v,w⟩ := GuaranteeResponseConsistency.hold_realizable _ valid
    have result : v = .payAfterHold (bankRight l) := w.2 () () (.recorded _) action
    rw [result] at w
    exact w
  · exact termination_read l
  exact (covered l).1

end Obligations.Audit.BookFill
