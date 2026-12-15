import Audit.BookTraceLoanAtlasBounds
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

def passes := testCash fs held ids test && check u p js

def model (k : Desk.Register) (rule : PolicyByFacts) (g : Question → Reply) :=
  (∀ i, inRegister sarbash k (fs i) (held i)) ∧ test (OriginTrace.totals fs) = true ∧
  solution u p Party Bank k rule g

theorem passes_exact (files : ∀ i, i ∈ ids) (cover : ∀ j, j ∈ js) :
    passes u p js fs held test ids = true ↔
      (∃ k, ∀ i, inRegister sarbash k (fs i) (held i)) ∧
      test (OriginTrace.totals fs) = true ∧ compatibleClaims (fun _ => ()) u p := by
  rw [passes,testCash,Bool.and_eq_true,Bool.and_eq_true,primary105 _ _ _ files,
    characterization,check_exact _ _ _ cover,and_assoc]

theorem exact_value (files : ∀ i, i ∈ ids) (cover : ∀ j, j ∈ js)
    (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j))
    (q : Request) (v : SuretyConsistency.filingModel.admissible q) (n : Nat) :
    (∃ k rule g, model u p fs held test k rule g ∧ g (issue q) = decisionOf n) ↔
      passes u p js fs held test ids = true ∧
      (bounds u p js q).1 ≤ n ∧ n ≤ (bounds u p js q).2 := by
  rw [passes_exact _ _ _ _ _ _ _ files cover,bounds_exact _ _ _ cover]
  constructor
  · rintro ⟨k,rule,g,⟨inside,cash,h⟩,hit⟩
    obtain ⟨ok,narrowed⟩ := (possible _ _ _ _ k valid q v n).mp ⟨rule,g,h,hit⟩
    exact ⟨⟨⟨k,inside⟩,cash,ok⟩,narrowed⟩
  rintro ⟨⟨⟨k,inside⟩,cash,ok⟩,narrowed⟩
  obtain ⟨rule,g,h,hit⟩ := (possible _ _ Party Bank k valid q v n).mpr ⟨ok,narrowed⟩
  exact ⟨k,rule,g,⟨inside,cash,h⟩,hit⟩

theorem simultaneous (files : ∀ i, i ∈ ids) (cover : ∀ j, j ∈ js)
    (valid : ∀ j, SuretyConsistency.filingModel.admissible (u j))
    (ok : passes u p js fs held test ids = true) :
    ∃ k rule left right,
      model u p fs held test k rule left ∧ model u p fs held test k rule right ∧
      ∀ q, SuretyConsistency.filingModel.admissible q →
        left (issue q) = decisionOf (bounds u p js q).1 ∧
        right (issue q) = decisionOf (bounds u p js q).2 ∧
        (left (issue q) ≠ right (issue q) ↔ (bounds u p js q).1 < (bounds u p js q).2) := by
  obtain ⟨⟨k,inside⟩,cash,compat⟩ := (passes_exact _ _ _ _ _ _ _ files cover).mp ok
  have le (q) (v : SuretyConsistency.filingModel.admissible q) :
      (bounds u p js q).1 ≤ (bounds u p js q).2 := by
    obtain ⟨n,h⟩ := inhabited _ _ compat q v
    obtain ⟨a,b⟩ := (bounds_exact _ _ _ cover q n).mpr h
    exact Nat.le_trans a b
  obtain ⟨rule,all⟩ := realize u p Party Bank k valid
  obtain ⟨left,a,l⟩ := all (fun q => (bounds u p js q).1)
    (fun q v => (bounds_exact _ _ _ cover q _).mp ⟨Nat.le_refl _,le q v⟩)
  obtain ⟨right,b,r⟩ := all (fun q => (bounds u p js q).2)
    (fun q v => (bounds_exact _ _ _ cover q _).mp ⟨le q v,Nat.le_refl _⟩)
  refine ⟨k,rule,left,right,⟨inside,cash,a⟩,⟨inside,cash,b⟩,?_⟩
  intro q v
  refine ⟨l q v,r q v,?_⟩
  rw [l q v,r q v]
  exact ⟨fun ne => Nat.lt_of_le_of_ne (le q v) (fun e => ne (congrArg decisionOf e)),
    fun lt e => Nat.ne_of_lt lt (decision_inj e)⟩
end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
