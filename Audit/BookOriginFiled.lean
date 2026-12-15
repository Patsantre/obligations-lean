import Audit.BookOriginLedger
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings BookChronology Identity Documents
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P I : Type} [DecidableEq P] {r : Profile}

def filedValue (s : Source P r) :=
  (BookSanctions.hearing s.court).readFiled (BookSanctions.file s.court)

theorem readPenalty (s : Source P r) (filed : s.court.terms.record ≠ none) :
    ∃ n, filedValue s = .ok n ∧ s.penalty = some n :=
  s.allowed.2.resolve_left filed

variable (src : I → Source P r)

def courtRecords := ∀ i j, linkedTopic (books src) (ties src) i j .penalty →
  (src i).court.terms.record ≠ none ∧ (src j).court.terms.record ≠ none ∧
  filedValue (src i) = filedValue (src j)

theorem filed_exact (facts : consistentFacts (books src) (fun _ => [])) (matching : sameLedgers src)
    (files : courtRecords src) :
    JointlyRealizable (together105 (books src) (ties src)) ↔
      compatibleDifferences (inputs src) (reference src) := by
  have pen : penalties src := by
    intro i j h
    obtain ⟨left,right,eq⟩ := files i j h
    obtain ⟨n,hn,a⟩ := readPenalty (src i) left
    obtain ⟨m,hm,b⟩ := readPenalty (src j) right
    rw [a,b,Except.ok.inj (hn.symm.trans (eq.trans hm))]
  exact (records_exact src facts matching).trans (and_iff_right pen)

theorem shared_register (facts : consistentFacts (books src) (fun _ => []))
    (matching : sameLedgers src) (files : courtRecords src)
    (register : (P × String × String × String × P × P × Surety.Moment) → Option Int)
    (extract : ∀ i n, (src i).difference = some n → register (reference src i) = some n) :
    JointlyRealizable (together105 (books src) (ties src)) := by
  apply (filed_exact src facts matching files).mpr
  intro i j n m id hn hm
  exact Option.some.inj ((extract i n hn).symm.trans ((congrArg register id).trans (extract j m hm)))

end Obligations.Audit.BookFill.Origin
