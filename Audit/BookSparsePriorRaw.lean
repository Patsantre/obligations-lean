import Audit.BookSparsePriorCheck
import Audit.BookSparseGrid
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

open Surety
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


variable (xs : I → Raw Id Party T) (ids : List I)

namespace Prior
variable [DecidableEq I] [DecidableEq T] (hold : Request → Bool) (prev : Selection)

def review (cover : ∀ i, i ∈ ids) : Option Verdict :=
  if pass : present xs ids = true then
    some (diagnose (cache (recovered xs ids cover pass) ids) hold prev ids)
  else none

theorem no_data (cover : ∀ i, i ∈ ids) :
    review xs ids hold prev cover = none ↔ ¬∃ es, backed xs es := by
  rw [← missing xs ids cover]
  unfold review verify
  split <;> simp

theorem evaluated (cover : ∀ i, i ∈ ids) (es : I → Episode T) (ok : backed xs es) :
    review xs ids hold prev cover = some (diagnose es hold prev ids) := by
  have eq (i) := (parse_exact ..).mpr (ok i)
  have yes : present xs ids = true :=
    List.all_eq_true.mpr (fun i _ => by simp [eq i])
  have same : recovered xs ids cover yes = es := by
    funext i
    exact Option.some.inj (((parse_exact ..).mpr (read_exact xs ids cover yes i)).symm.trans (eq i))
  rw [review,dif_pos yes,cache_exact,same]

theorem complete_review (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register) :
    ∃ rule base, (∀ p, Atlas.serves P B k rule (changeLaw p base)) ∧
      ∀ {I T Id Party : Type} [DecidableEq I] [DecidableEq T] [DecidableEq Id] [DecidableEq Party]
        (xs : I → Raw Id Party T) (ids : List I) (cover : ∀ i, i ∈ ids)
        (hold : Request → Bool) (prev : Selection) (es : I → Episode T), backed xs es →
        let keep := preserves es hold P B k rule (changeLaw prev base)
        let result := review xs ids hold prev cover
        (result = some .conflict ↔ ¬compatible es P B k) ∧
        (result = some .revise ↔ compatible es P B k ∧ ¬keep) ∧
        (result = some .accepted ↔ keep) := by
  obtain ⟨rule,base,all,e⟩ := before_cases P B k
  refine ⟨rule,base,all,?_⟩
  intro I T Id Party _ _ _ _ xs ids cover hold prev es ok
  simp only [evaluated xs ids hold prev cover es ok,Option.some.injEq,e es hold prev,together]
  exact diagnose_exact es hold prev ids cover
end Prior
end Payments
end Obligations.Audit.BookFill.Sparse
