import Audit.BookTraceLoanAtlasEquivalent
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Atlas
open Versions.Catalog Identity

variable {D : Type _} (fs : D → Desk.Form Party Bank) (locks : D → Bool)
  (rule : PolicyByFacts) (g : Question → Reply)

theorem replace_choice (h : complete fs locks rule g) (pick : Selection) :
    complete fs locks rule (changeLaw pick g) := by
  obtain ⟨ts,next,ok,keep,all,prior,_⟩ := h
  have good := changed_sound pick ok
  refine ⟨ts,next,good,keep,?_,?_,fun i c => both _ good _ _⟩
  · intro M use
    exact ⟨(all M use).1,reselect _ _ _ (all M use).2⟩
  intro M ix J atFile xs
  let src := next ∘ Sum.inl ∘ ix
  let v := hearings atFile xs src
  obtain ⟨_,result⟩ := prior M ix J atFile xs
  obtain ⟨cert,cash⟩ := (cash_exact ..).mp ((six_exact ..).mp result).1
  exact ⟨fun j => award pick (requestsAt src v j),(six_exact ..).mpr
    ⟨(cash_exact ..).mpr ⟨reselect _ _ _ cert,cash⟩,fun j => changed_issue ..⟩⟩

theorem move (h : complete fs locks rule g) (r : Reading) :
    ∃ f, complete fs locks rule f ∧ respects r f ∧
      (∀ q : Question, q.q ≠ paragraph .suit → f q = g q) ∧
      ∀ q, SuretyConsistency.filingModel.admissible q → f (issue q) = g (issue (project r q)) := by
  have ok : sound g := by obtain ⟨_,_,a,_⟩ := h; exact a
  have assigned (q : Request) : ∃ n : Nat, SuretyConsistency.filingModel.admissible q →
      g (issue q) = decisionOf n := by
    by_cases v : SuretyConsistency.filingModel.admissible q
    · obtain ⟨n,_,e⟩ := ok (issue q) v
      exact ⟨n,fun _ => e⟩
    exact ⟨0,fun e => (v e).elim⟩
  let pick : Selection := fun q => (assigned q).choose
  refine ⟨_,replace_choice _ _ _ _ h (pick ∘ project r),respects_choice r g pick,
    fun q ne => by rw [changeLaw,dif_neg ne],?_⟩
  intro q v
  obtain ⟨valid,lo,hi,_⟩ := projection r q v
  have answer : g (issue (project r q)) = decisionOf (pick (project r q)) :=
    (assigned _).choose_spec valid
  have fit := required valid ok answer
  rw [lo,hi] at fit
  rw [changed_issue,award,Function.comp_apply,Nat.max_eq_right fit.1,Nat.min_eq_right fit.2,answer]
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
