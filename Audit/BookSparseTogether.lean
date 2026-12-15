import Audit.BookSparseInterval
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

variable (es : I → Episode T)
  (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

def compatible :=
  ∃ rule g o, Atlas.serves P B k rule g ∧ runs (plans es) g o

theorem together :
    compatible es P B k ↔ criterion es := by
  constructor
  · rintro ⟨_,g,o,⟨_,_,safe,_⟩,all⟩
    exact required_fields es g safe o all
  rintro ⟨ok,check⟩
  obtain ⟨n,bound,same⟩ := (intervals_exact ..).mpr check
  obtain ⟨o,fitO⟩ := common_sheet es n same ok
  obtain ⟨pick,hit⟩ := extend_targets (fun i => (es i).s.filing) n
    ⟨bound,fun i j e => same i j (.inr e)⟩
  obtain ⟨law,_,each,_⟩ := Atlas.universal P
  obtain ⟨rule,all⟩ := each B k
  let g := changeLaw pick (applyContext law rule)
  have cert : Atlas.serves P B k rule g := all pick
  have good : sound g := by obtain ⟨_,_,s,_⟩ := cert; exact s
  refine ⟨rule,g,o,cert,?_⟩
  intro i b hb
  change b = BookChronology.input (es i).s at hb
  subst b
  refine (fit (es i) _ good _).mpr ⟨n i,?_,ok.1 i,fitO i⟩
  exact (changed_issue _ _ _).trans (congrArg decisionOf (hit i))

theorem each_works (h : criterion es) (i : I) :
    works (refs (es i).s) (plan (es i).s)
      (fun a => a = BookChronology.input (es i).s) sarbash :=
  (certified _ _ (es i).payment (es i).suit).mpr (h.1.1 i)
end Payments
end Obligations.Audit.BookFill.Sparse
