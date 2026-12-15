import Audit.BookTraceLoanAtlasRange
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

variable {J : Type _} (u : J → Request) (p : J → Protected)

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)

def solution (rule : PolicyByFacts) (g : Question → Reply) :=
  serves P B k rule g ∧ observations u p g

theorem sound_of {rule : PolicyByFacts} {g : Question → Reply}
    (h : solution u p P B k rule g) : sound g := by
  obtain ⟨⟨_,_,ok,_⟩,_⟩ := h
  exact ok

def free (choice : Selection) :=
  ∀ q, SuretyConsistency.filingModel.admissible q → allowed u p q (choice q)

theorem realize (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j)) :
    ∃ rule, ∀ choice, free u p choice →
      ∃ g, solution u p P B k rule g ∧
        ∀ q, SuretyConsistency.filingModel.admissible q → g (issue q) = decisionOf (choice q) := by
  obtain ⟨law,_,each,_⟩ := universal P
  obtain ⟨rule,all⟩ := each B k
  refine ⟨rule,?_⟩
  intro choice fit
  have hit (q : Request) (ok : SuretyConsistency.filingModel.admissible q) :
      changeLaw choice (applyContext law rule) (issue q) = decisionOf (choice q) := by
    obtain ⟨a,b,_⟩ := fit q ok
    rw [changed_issue,award,Nat.max_eq_right a,Nat.min_eq_right b]
  exact ⟨_,⟨all choice,fun j =>
    ⟨_,hit _ (valid j),(fit _ (valid j)).2.2 j rfl⟩⟩,hit⟩

theorem band (h : compatibleClaims (fun _ => ()) u p) :
    ∃ low high : Selection, free u p low ∧ free u p high ∧
      ∀ q, SuretyConsistency.filingModel.admissible q →
      ∀ n, allowed u p q n ↔ low q ≤ n ∧ n ≤ high q := by
  have both (q : Request) : ∃ a b, SuretyConsistency.filingModel.admissible q →
      a ≤ b ∧ ∀ n, allowed u p q n ↔ a ≤ n ∧ n ≤ b := by
    by_cases v : SuretyConsistency.filingModel.admissible q
    · obtain ⟨a,b,t⟩ := interval _ _ h q v
      exact ⟨a,b,fun _ => t⟩
    exact ⟨0,0,fun e => (v e).elim⟩
  let lo := fun q => (both q).choose
  let hi := fun q => (both q).choose_spec.choose
  have spec (q) := (both q).choose_spec.choose_spec
  exact ⟨lo,hi,fun q v => ((spec q v).2 _).mpr ⟨Nat.le_refl _,(spec q v).1⟩,
    fun q v => ((spec q v).2 _).mpr ⟨(spec q v).1,Nat.le_refl _⟩,fun q v => (spec q v).2⟩

theorem possible (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j))
    (q : Request) (ok : SuretyConsistency.filingModel.admissible q) (n : Nat) :
    (∃ rule g, solution u p P B k rule g ∧ g (issue q) = decisionOf n) ↔
      compatibleClaims (fun _ => ()) u p ∧ allowed u p q n := by
  constructor
  · rintro ⟨rule,g,h,hit⟩
    have soundG := sound_of _ _ _ _ _ h
    exact ⟨consistent _ _ soundG h.2 valid,limits _ _ soundG h.2 ok hit⟩
  rintro ⟨compat,good⟩
  obtain ⟨lo,_,first,_⟩ := band _ _ compat
  let custom : Selection := fun r => if fieldsOf r = fieldsOf q then n else lo r
  have fits : free u p custom := by
    intro r v
    simp only [custom]
    split
    · rename_i e
      rw [(fields_exact ..).mp e]; exact good
    exact first _ v
  obtain ⟨rule,all⟩ := realize u p P B k valid
  obtain ⟨g,model,hit⟩ := all custom fits
  exact ⟨rule,g,model,by simpa [custom] using hit q ok⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
