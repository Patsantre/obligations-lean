import Audit.BookEventArchive
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Origin Documents
open IndependentGuarantee.GuarantorLiability (Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)

variable (a : Archive P) (src : I → Source P r)

def missingAgreement :=
  ∀ i j, linkedTopic (books src) (ties src) i j .penalty →
    (src i).court.terms.record = none → (src i).penalty = (src j).penalty

def joint := JointlyRealizable
  (simultaneous105 (books src) (links (books src)) (historiesFrom (books src)) (ties src))

theorem archive_exact (read : ∀ i, FromArchive a (src i)) :
    joint src ↔ missingAgreement src := by
  have data := facts a.journal (books src) (fun i => (read i).payment)
  unfold joint
  rw [filings_exact _ _ data,records_exact _ data (same_bank a src read)]
  constructor
  · exact fun h i j key _ => h.1 i j key
  intro agree
  constructor
  · intro i j key
    by_cases missing : (src i).court.terms.record = none
    · exact agree i j key missing
    have eq := same_court a src read i j key.1
    have other := missing
    rw [eq] at other
    obtain ⟨n,hn,left⟩ := readPenalty (src i) missing
    obtain ⟨m,hm,right⟩ := readPenalty (src j) other
    unfold filedValue at hn hm
    rw [eq,hm] at hn
    rw [left,right,Except.ok.inj hn]
  intro i j n m id hn hm
  have x := (read i).observed n hn
  change bankKey (src i).bank = bankKey (src j).bank at id
  rw [id,(read j).observed m hm] at x
  exact (Option.some.inj x).symm

theorem filed_joint (read : ∀ i, FromArchive a (src i))
    (filed : ∀ i, (src i).court.terms.record ≠ none) : joint src :=
  (archive_exact a src read).mpr (fun i _ _ bad => False.elim (filed i bad))

end Obligations.Audit.BookFill.Events
