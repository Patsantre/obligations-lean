import Audit.BookTraceConflict
import Audit.BookVersionsContextAll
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


open Versions.Catalog
variable {r : Profile} {D : Type _} {fs : D → Desk.Form Party Bank}
  (ts : ∀ i, File (fs i) r) (held : D → Bool)
local notation "A" => addOpen (sources ts)
local notation "L" => retainLocks (P := Party) (r := r) (fun i => held i = true)

def follows (rule : PolicyByFacts) :=
  ∀ i, ∃ b, exactSource ts i b ∧ retains A L i b ∧ reflects b (byFacts rule)

theorem restrict {J : Type _} (use : J → D) {rule : PolicyByFacts}
    (h : follows ts held rule) :
    follows (fs := fs ∘ use) (fun j => ts (use j)) (held ∘ use) rule := by
  intro i
  cases i with
  | inl j => exact h (.inl (use j))
  | inr j => exact h (.inr j)

def certified (law : Law) (rule : PolicyByFacts) :=
  ∃ next : D ⊕ OpenFile Party r → Origin.Source Party r,
    sound (applyContext law rule) ∧
    (∀ i, exactSource ts i (next i) ∧ retains A L i (next i) ∧ reflects (next i) (byFacts rule)) ∧
    ∀ (I : Type) (use : I → D ⊕ OpenFile Party r),
      settlement ((A) ∘ use) ((L) ∘ use) (next ∘ use) ∧
      certifiedBy (next ∘ use) (applyContext law rule)

theorem certify {law : Law} (h : coversSources Party r law) {rule : PolicyByFacts}
    (ok : follows ts held rule) : certified ts held law rule := by
  let next := fun i => (ok i).choose
  have spec (i) := (ok i).choose_spec
  have good := (h.1.2 rule).1
  refine ⟨next,good,spec,?_⟩
  intro I use
  have cert := h.2.2 I (next ∘ use) rule (fun i => (spec (use i)).2.2)
  have joint := law_implies_combined _ ((certified_exact _).mpr ⟨_,good,cert⟩)
  exact ⟨⟨fun i => (spec (use i)).2.1.1,fun i b => (spec (use i)).2.1.2.1 (.inl b),
    fun i => (spec (use i)).2.1.2.2,joint⟩,cert⟩

theorem certified_strict {law : Law} {rule : PolicyByFacts}
    (h : certified ts held law rule) : strict ts held := by
  obtain ⟨next,good,ok,all⟩ := h
  exact ⟨next,_,good,fun i => ⟨(ok i).1,(ok i).2.1⟩,all⟩

end OriginTrace
end Obligations.Audit.BookFill.Intake
