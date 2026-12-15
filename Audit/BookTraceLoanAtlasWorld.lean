import Audit.BookTraceLoanAtlasAnswers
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

def complete :=
  ∃ (ts : ∀ i, File (fs i) sarbash)
    (next : D ⊕ OpenFile Party sarbash → Origin.Source Party sarbash),
    let a := addOpen (sources ts)
    let l := retainLocks (P := Party) (r := sarbash) (fun i => locks i = true)
    sound g ∧
    (∀ i, exactSource ts i (next i) ∧ retains a l i (next i) ∧ reflects (next i) (byFacts rule)) ∧
    (∀ (M : Type) (use : M → D ⊕ OpenFile Party sarbash),
      settlement (a ∘ use) (l ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) g) ∧
    (∀ (M : Type) (ix : M → D) (J : Type 1) (atFile : J → M) (xs : J → Lawsuits String Party),
      let src := next ∘ Sum.inl ∘ ix
      ∃ target, six src (hearings atFile xs src) g target (fun cash => cash = OriginTrace.totals (fs ∘ ix))) ∧
    ∀ i c, Due.ready (fs i) c = true →
      resolves g (fs i) c ∧ ∀ r, resolves g (fs i) (Timing.project r c)

theorem base (h : complete fs locks rule g) : reconstructed fs locks sarbash := by
  obtain ⟨ts,next,ok,keep,all,_⟩ := h
  exact ⟨ts,next,g,ok,fun i => ⟨(keep i).1,(keep i).2.1⟩,all⟩

theorem build (law : Law) (h : governed fs locks law rule) (pick : Selection) :
    complete fs locks rule (changeLaw pick (applyContext law rule)) := by
  obtain ⟨ts,next,ok,keep,all⟩ := h
  have good := changed_sound pick ok
  refine ⟨ts,next,good,keep,?_,?_,fun i c => both _ good _ _⟩
  · intro M use
    exact ⟨(all M use).1,reselect _ _ _ (all M use).2⟩
  intro M ix J atFile xs
  let src := next ∘ Sum.inl ∘ ix
  let v := hearings atFile xs src
  refine ⟨fun j => award pick (requestsAt src v j),(six_exact ..).mpr
    ⟨(cash_exact ..).mpr ⟨reselect _ _ _ (all M (Sum.inl ∘ ix)).2,?_⟩,fun j => changed_issue ..⟩⟩
  exact funext fun i => totals_exact (fs ∘ ix) (i := i) (ts (ix i)) (keep (.inl (ix i))).2.1.1

end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
