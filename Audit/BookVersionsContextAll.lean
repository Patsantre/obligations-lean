import Audit.BookVersionsContextJoint
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

open Origin Sales.Timed Paragraphs ParagraphSources BookSuretyPayment


open Intake.Desk
variable {B : Type} [DecidableEq B] {D : Type _} (ws : D → World P B r)

def withOpen (law : Law) :=
  Catalog.usingLaw (Catalog.addOpen (fun i => (ws i).source))
    (Catalog.retainLocks (fun i => (ws i).held = true)) law

theorem contextual_exact {law : Law} (h : coversSources P r law) :
    withOpen ws law ↔ World.jointly ws := by
  have ready : Catalog.ready (fun i => (ws i).source) (fun i => (ws i).held = true) :=
    ⟨fun i => (ws i).matchesSource.anchor,fun i _ => (ws i).matchesSource.movable⟩
  exact Catalog.using_exact _ _ (Catalog.extended_ready _ _ ready) h

theorem full_scope (P : Type) [DecidableEq P] (r : Profile) :
    ∃ law, coversSources P r law ∧
      (∀ (B : Type) [DecidableEq B] (k : Intake.Desk.Register),
        withOpen (fun w : Recorded P B r k => w.val) law) ∧
      (∀ (B : Type) [DecidableEq B] (J : Type 1) (xs : J → World P B r),
        withOpen xs law ↔ ∃ k, faithful xs k) ∧
      ∀ left right (q : Question), q.q ≠ relief → q.q ≠ bank20 →
        applyContext law left q = applyContext law right q := by
  obtain ⟨law,h⟩ := common_law P r
  have good := covered_by_common h
  refine ⟨law,good,?_,?_,context_independent law⟩
  · intro B inst k
    exact (contextual_exact _ good).mpr (simultaneous k r)
  intro B inst J xs
  exact (contextual_exact xs good).trans (faithful_exact xs)

theorem no_override (law : Law) (h : coversSources String sarbash law) :
    ¬withOpen (fun w : World String Nat sarbash => w) law :=
  fun ok => unrestricted_fails ((contextual_exact _ h).mp ok)

end Obligations.Audit.BookFill.Versions
