import Audit.BalanceSelectionProof

namespace Obligations.Audit.BalanceSelection
open Consistency Composition BalanceLinks RegistryBranches RegistryExtension
open RegistrySearch ParagraphFields LocalVariants
open BalanceHistory (File)
open SettlementPaths (Date)
open Surety (Moment)
variable {I J K : Type} [DecidableEq I]
  (old : List SettlementSeries.Receipt) (xs : File I)
  (rs : I → SettlementReview.Record) (n : I → Option Nat)
  (uses : J → App I K) (dates : J → Moment)
  (addr : K → Address I) (a : Date)
variable [DecidableEq J]
  [∀ j, Decidable ((RegistryArchive.dated uses dates j).applies (projection xs a))]
  (claims : List I) (ids : List J) (keys : List K)
  (seed : ∀ j, Evidence (RegistryArchive.dated uses dates j) (projection xs a))
  (roster : ∀ i, i ∈ claims) (cover : ∀ j, j ∈ ids) (fields : ∀ k, k ∈ keys)

theorem fixed_iff (mask : J → K → Bool) (foot : Footprint uses mask)
    (ready : RegistryArchive.Ready uses dates (projection xs a)) :
    check old xs rs n uses dates addr a claims ids keys seed = true ↔
      review old xs rs n uses dates addr a mask claims ids keys seed = true := by
  rw [check_iff _ _ _ _ _ _ _ _ _ _ _ _ roster cover fields ready,
    review_iff _ _ _ _ _ _ _ _ _ _ _ _ _ roster cover fields foot ready]

def legal (d : Date) := (BalanceLinks.model old xs rs n uses dates addr).admissible d

variable [∀ d j, Decidable ((RegistryArchive.dated uses dates j).applies (projection xs d))]
  (proofs : ∀ d, legal old xs rs n uses dates addr d →
    ∀ j, Evidence (RegistryArchive.dated uses dates j) (projection xs d))

theorem joint_iff :
    JointlyRealizable (BalanceLinks.model old xs rs n uses dates addr) ↔
    ∀ d, ∀ h : legal old xs rs n uses dates addr d,
      check old xs rs n uses dates addr d claims ids keys (proofs d h) = true := by
  constructor
  · intro joint d h
    exact (check_iff _ _ _ _ _ _ _ _ _ _ _ _ roster cover fields h.2.2).mpr ⟨h,joint d h⟩
  intro tested d h
  exact ((check_iff _ _ _ _ _ _ _ _ _ _ _ _ roster cover fields h.2.2).mp (tested d h)).2

end Obligations.Audit.BalanceSelection
