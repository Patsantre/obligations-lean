import Audit.BookDeriveSecurity
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def dispatch : Recipe ⟨.security,16⟩ := by
  rintro ⟨K,P,eq,eq₁,_⟩ a
  apply Subtype.mk
  intro valid
  obtain ⟨v,w⟩ := GuaranteeReleaseConsistency.dispatch_realizable a valid
  have run := GuaranteeReleaseConsistency.release_result a.history a.cut.day valid
  exact ⟨v,congrArg some (w.2 () () (.recorded _) run).symm,w⟩

def earnest : Recipe ⟨.security,24⟩ := by
  rintro ⟨K,P,eq,eq₁,_⟩ a
  apply Subtype.mk
  intro valid
  obtain ⟨v,w⟩ := EarnestConsistency.earnest_realizable a valid
  obtain ⟨ordered,parties,purpose,rows,book,sum⟩ := valid
  have run := a.history.file.priceAssessment a.history.issued a.cut rows a.history.paid ordered book sum parties purpose
  exact ⟨v,congrArg some (pair (w.2 () () (.recorded _) run)
    (w.2 () () (.settlement _) ⟨_,run,rfl⟩)).symm,w⟩

open SuretyConsistency Surety

theorem posted (a : Assessment ProceedsHistory Priority) (d : Distribution)
    (w : proceedsModel.possible a (some d)) :
    a.history.balances.distribute a.history.available a.reading = .ok d := by
  obtain ⟨⟨⟨senior,junior⟩,cash,day⟩,cut,known,p⟩ := a
  obtain ⟨c,s,l,⟨rc,rs⟩⟩ := d
  obtain ⟨t,h,g,u,v⟩ := w
  cases p <;> simp [Balances.distribute,pure,Except.pure,bind,Except.bind] at *
  all_goals split <;> simp_all <;> omega

def proceeds : Method ⟨.security,9⟩ := by
  intro _ a
  refine ⟨some (a.history.balances.distribute a.history.available a.reading).toOption,?_⟩
  intro v w
  apply congrArg some
  cases e : a.history.balances.distribute a.history.available a.reading with
  | ok d => exact w.2 () () (.posted _) e
  | error _ =>
    cases v with
    | none => rfl
    | some d =>
      have bad := posted a d w.1
      rw [e] at bad
      contradiction

end Obligations.Audit.BookDerive
