import Audit.BookTraceLoanAtlasWorld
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

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
local notation "Docs" => fun w : Domain P B sarbash k => Prod.fst (Subtype.val w)
local notation "Locks" => fun w : Domain P B sarbash k => Prod.snd (Subtype.val w)

def serves (rule : PolicyByFacts) (g : Question → Reply) :=
  complete Docs Locks rule g

theorem register (law : Law) (covers : coversSources P sarbash law) :
    ∃ rule, ∀ pick, serves P B k rule (changeLaw pick (applyContext law rule)) := by
  obtain ⟨rule,h⟩ := register_rule (Bank := B) k covers
  exact ⟨rule,fun pick => build Docs Locks rule law
    (h _ Docs Locks (fun w => w.property)) pick⟩

theorem across (law : Law) (a b : PolicyByFacts) (pick : Selection) (q : Question)
    (court : q.q ≠ relief) (bank : q.q ≠ bank20) :
    changeLaw pick (applyContext law a) q = changeLaw pick (applyContext law b) q := by
  simp only [changeLaw,context_independent law a b q court bank]

theorem universal :
    ∃ law, coversSources P sarbash law ∧
      (∀ (Bank : Type) [DecidableEq Bank] (k : Desk.Register),
        ∃ rule, ∀ pick, serves P Bank k rule (changeLaw pick (applyContext law rule))) ∧
      ∀ a b pick (q : Question), q.q ≠ relief → q.q ≠ bank20 →
        changeLaw pick (applyContext law a) q = changeLaw pick (applyContext law b) q := by
  obtain ⟨law,h⟩ := common_law P sarbash
  have covers := covered_by_common h
  exact ⟨law,covers,fun B _ k => register P B k law covers,across law⟩

theorem common_extension {D : Type _} (fs : D → Desk.Form P B) (locks : D → Bool) :
    reconstructed fs locks sarbash ↔
      ∃ (k : Desk.Register) (rule : PolicyByFacts) (g : Question → Reply),
        (∀ i, inRegister sarbash k (fs i) (locks i)) ∧ serves P B k rule g := by
  constructor
  · intro h
    obtain ⟨k,inside⟩ := (characterization ..).mp h
    obtain ⟨law,_,each,_⟩ := universal P
    obtain ⟨rule,all⟩ := each B k
    exact ⟨k,rule,_,inside,all minimum⟩
  rintro ⟨k,_,_,ok,_⟩
  exact coherent _ _ _ k ok
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
