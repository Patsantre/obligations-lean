import Audit.BookTraceLaw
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
variable {D : Type _} (fs : D → Desk.Form Party Bank) (held : D → Bool)

def governed (law : Law) (rule : PolicyByFacts) :=
  ∃ ts : ∀ i, File (fs i) sarbash, certified ts held law rule

theorem register_rule (k : Desk.Register) {law : Law} (h : coversSources Party sarbash law) :
    ∃ rule, ∀ (J : Type _) (xs : J → Desk.Form Party Bank) (locks : J → Bool),
      (∀ j, inRegister sarbash k (xs j) (locks j)) → governed xs locks law rule := by
  obtain ⟨ts,joint⟩ := all105 (Party := Party) (Bank := Bank) k
  have ok := (strict_exact _ _).mp joint
  refine ⟨derive (addOpen (sources ts)) (retainLocks (fun i => i.val.2 = true)),?_⟩
  intro J xs locks member
  let use : J → Domain Party Bank sarbash k := fun j => ⟨(xs j,locks j),member j⟩
  exact ⟨fun j => ts (use j),certify _ _ h
    (restrict ts (fun w => w.val.2) use (chooseFiles _ _ ok))⟩

theorem governed_exact {law : Law} (h : coversSources Party sarbash law) :
    (∃ rule, governed fs held law rule) ↔ reconstructed fs held sarbash := by
  constructor
  · rintro ⟨rule,ts,good⟩
    exact ⟨ts,certified_strict _ _ good⟩
  intro result
  obtain ⟨k,member⟩ := (characterization _ _ _).mp result
  obtain ⟨rule,all⟩ := register_rule (Bank := Bank) k h
  exact ⟨rule,all D fs held member⟩

theorem universal105 (P : Type) [DecidableEq P] :
    ∃ law, coversSources P sarbash law ∧
      (∀ (B : Type) [DecidableEq B] (k : Desk.Register),
        ∃ rule, ∀ (J : Type _) (xs : J → Desk.Form P B) (locks : J → Bool),
          (∀ j, inRegister sarbash k (xs j) (locks j)) → governed xs locks law rule) ∧
      ∀ left right (q : Identity.Question), q.q ≠ relief → q.q ≠ bank20 →
        applyContext law left q = applyContext law right q := by
  obtain ⟨law,h⟩ := common_law P sarbash
  have good := covered_by_common h
  exact ⟨law,good,fun _ _ k => register_rule k good,context_independent law⟩

theorem screen_exact {I : Type} (xs : I → Desk.Form Party Bank) (locks : I → Bool)
    (ids : List I) (cover : ∀ i, i ∈ ids) {law : Law} (h : coversSources Party sarbash law) :
    Desk.compact xs locks sarbash ids = true ↔ ∃ rule, governed xs locks law rule :=
  (primary105 _ _ _ cover).trans (governed_exact _ _ h).symm

end OriginTrace
end Obligations.Audit.BookFill.Intake
