import Audit.BookSparseDocumentsTest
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

variable [DecidableEq I]

@[noinline] def remember {X : Type} (i : I) (v : X) (prior : I → X) : I → X :=
  fun j => if j = i then v else prior j

def cache {X : Type} (src : I → X) (keys : List I) :=
  keys.foldr (fun i prior => remember i (src i) prior) src

theorem cache_exact {X : Type} (src : I → X) (keys : List I) : cache src keys = src := by
  induction keys with
  | nil => rfl
  | cons i keys ih =>
    change remember i (src i) (cache src keys) = src
    rw [ih]
    funext j
    by_cases h : j = i <;> simp [remember,h]

variable [DecidableEq T]
def fast (cover : ∀ i, i ∈ ids) : Option Bool :=
  if pass : present xs ids = true then some (check (cache (recovered xs ids cover pass) ids) ids)
  else none

theorem fast_eq (cover : ∀ i, i ∈ ids) : fast xs ids cover = verify xs ids cover := by
  simp [fast,verify,cache_exact]

end Payments
end Obligations.Audit.BookFill.Sparse
