import Audit.BookTraceLoanAtlasQuery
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

def canonical (q : Request) : Request :=
  ⟨⟨maximum q,minimum q,maximum q,0⟩,q.cut,q.knownThrough,()⟩

theorem ordered (q : Request) (v : SuretyConsistency.filingModel.admissible q) :
    minimum q ≤ maximum q := by
  change q.history.lower ≤ q.history.upper at v
  unfold minimum maximum
  omega

theorem normalized (q : Request) (v : SuretyConsistency.filingModel.admissible q) :
    SuretyConsistency.filingModel.admissible (canonical q) ∧
    minimum (canonical q) = minimum q ∧ maximum (canonical q) = maximum q := by
  have le := ordered q v
  refine ⟨le,?_,?_⟩
  · exact Nat.min_eq_right le
  exact Nat.min_self _

theorem twice (q : Request) (v : SuretyConsistency.filingModel.admissible q) :
    canonical (canonical q) = canonical q := by
  obtain ⟨_,a,b⟩ := normalized q v
  unfold canonical at *
  rw [a,b]

theorem same (q r : Request) :
    canonical q = canonical r ↔ minimum q = minimum r ∧ maximum q = maximum r ∧
      q.cut = r.cut ∧ q.knownThrough = r.knownThrough := by
  simp only [canonical,Assessment.mk.injEq,SuretyConsistency.FilingBounds.mk.injEq]
  constructor
  · rintro ⟨⟨a,b,_⟩,c,d,_⟩
    exact ⟨b,a,c,d⟩
  rintro ⟨a,b,c,d⟩
  exact ⟨⟨b,a,b,trivial⟩,c,d,trivial⟩

inductive Reading where
  | full
  | interval
  deriving DecidableEq

def project : Reading → Request → Request
  | .full => id
  | .interval => canonical

variable (r : Reading)

theorem projection (q : Request) (v : SuretyConsistency.filingModel.admissible q) :
    SuretyConsistency.filingModel.admissible (project r q) ∧
    minimum (project r q) = minimum q ∧ maximum (project r q) = maximum q ∧
    project r (project r q) = project r q := by
  cases r
  · exact ⟨v,rfl,rfl,rfl⟩
  obtain ⟨a,b,c⟩ := normalized q v
  exact ⟨a,b,c,twice q v⟩

def respects (g : Question → Reply) :=
  ∀ q, SuretyConsistency.filingModel.admissible q → g (issue q) = g (issue (project r q))

theorem respects_choice (f : Question → Reply) (pick : Selection) :
    respects r (changeLaw (pick ∘ project r) f) := by
  intro q v
  obtain ⟨_,a,b,c⟩ := projection r q v
  simp only [changed_issue,award,Function.comp_apply,a,b,c]

end Atlas
end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
