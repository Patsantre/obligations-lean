import Audit.BookTraceLoanAtlasMove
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

variable {J : Type} (u : J → Request) (p : J → Protected)

variable (js : List J)

variable {I : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (test : (I → Cash → Nat) → Bool) (ids : List I)

variable (r : Reading)
local notation "V" => project r ∘ u

theorem transfer (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j))
    (q : Request) (v : SuretyConsistency.filingModel.admissible q) (n : Nat) :
    (∃ k rule g, model u p fs held test k rule g ∧ respects r g ∧ g (issue q) = decisionOf n) ↔
      (∃ k rule g, model V p fs held test k rule g ∧ g (issue (project r q)) = decisionOf n) := by
  constructor
  · rintro ⟨k,rule,g,⟨inside,cash,h,obs⟩,same,hit⟩
    refine ⟨k,rule,g,⟨inside,cash,h,?_⟩,(same q v).symm.trans hit⟩
    intro j
    obtain ⟨a,e,z⟩ := obs j
    exact ⟨a,(same _ (valid j)).symm.trans e,z⟩
  rintro ⟨k,rule,g,⟨inside,cash,h,obs⟩,hit⟩
  obtain ⟨f,good,same,_,copy⟩ := move _ _ _ _ h r
  refine ⟨k,rule,f,⟨inside,cash,good,?_⟩,same,(copy q v).trans hit⟩
  intro j
  obtain ⟨a,e,z⟩ := obs j
  exact ⟨a,(copy _ (valid j)).trans e,z⟩

theorem value_under (files : ∀ i, i ∈ ids) (cover : ∀ j, j ∈ js)
    (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j))
    (q : Request) (v : SuretyConsistency.filingModel.admissible q) (n : Nat) :
    (∃ k rule g, model u p fs held test k rule g ∧ respects r g ∧ g (issue q) = decisionOf n) ↔
      passes V p js fs held test ids = true ∧
      (bounds V p js (project r q)).1 ≤ n ∧ n ≤ (bounds V p js (project r q)).2 :=
  (transfer _ _ _ _ _ _ valid q v n).trans
    (exact_value _ _ _ _ _ _ _ files cover (fun j => (projection r _ (valid j)).1)
      _ (projection r _ v).1 n)
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
