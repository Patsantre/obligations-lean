import Audit.BookOverlapUniform
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings BookChronology Identity Documents
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P I : Type} [DecidableEq P] {r : Profile}

variable (src : I → Source P r)
variable (edge : Portfolio.Links I) (scope : (I → Lawsuits String P) → Prop)

theorem register_exact (facts : consistentFacts (books src) (fun _ => []))
    (matching : sameLedgers src) (live : ∃ h, scope h) :
    JointlyRealizable (simultaneous105 (books src) edge scope (ties src)) ↔
      (penalties src ∧ compatibleDifferences (inputs src) (reference src)) ∧
        worldRanges (books src) edge scope := by
  rw [simultaneous_exact _ _ _ _ live,← records_exact src facts matching,
    baseline_iff _ _ facts,picks_iff,finite_iff]

theorem uniform_register (facts : consistentFacts (books src) (fun _ => []))
    (matching : sameLedgers src) (files : courtRecords src)
    (register : (P × String × String × String × P × P × Surety.Moment) → Option Int)
    (extract : ∀ i n, (src i).difference = some n → register (reference src i) = some n) :
    JointlyRealizable (simultaneous105 (books src) (links (books src))
      (consistentFacts (books src)) (ties src)) :=
  (uniform_original _ _ facts).mpr (shared_register src facts matching files register extract)

end Obligations.Audit.BookFill.Origin
