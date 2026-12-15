import Audit.BookSparseBankSheet
import Audit.BookBankGapTests
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}
namespace BankRevision
open BookBankGap
open IndependentGuarantee.BeneficiaryLiability (Shares)
open GuaranteeResponseConsistency.Liability
variable (c : BookBankGap.Case) (d : Int)
open Revision Intake Intake.OriginTrace Intake.OriginTrace.Capital
variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Desk.Register)
    (rule : PolicyByFacts) (base : Question → Reply) (required : Question → Prop)
open Origin Sales.Timed BookSuretyPayment
variable (s : Origin.Source P sarbash)
local notation "C" => Origin.bankData s.bank
local notation "R" => byFacts (P := P) rule
local notation "N" => Versions.share s R

variable {T : Type} (src : I → Origin.Source P sarbash)
    (ds : I → Int) (tags : I → Field → T)

def table (s : Origin.Source P sarbash) : Field → Int :=
  BookBankGap.sheet (distribute (bankData s.bank) (Versions.share s R)) (fee s,fee s)

def archive (i : I) := tagged (bankData (src i).bank) (ds i) (tags i)

def records (g : Question → Reply) :=
  ∀ i, g (lossQ (bankData (src i).bank)) =
    put (lossQ (bankData (src i).bank)) (distribute (bankData (src i).bank) (Versions.share (src i) R))

def matching :=
  (∀ i, ds i = net P rule (src i)) ∧
  ∀ i j k, tags i k = tags j k → table P rule (src i) k = table P rule (src j) k

theorem computed_fields (r : reflects s R) (ok : sound base)
    (a : base (lossQ C) = put (lossQ C) (distribute C N))
    (o : Field → Int) :
    (∀ i, agrees (rows C d i) base o) ↔ d = net P rule s ∧ o = table P rule s := by
  have b := original_fee P base s ok
  have bounds := ((amount_exact ..).mp (Versions.legal s R r)).1
  have part := (realize C N bounds.1 bounds.2).2
  rw [fields _ _ _ ok _ _ a b,stated,part]
  exact and_congr eq_comm Iff.rfl

theorem family (valid : ∀ i, reflects (src i) R) (ok : sound base)
    (a : records P rule src base) :
    (∃ o, runs (archive P src ds tags) base o) ↔ matching P rule src ds tags := by
  have one (i) (o : Ledger Amount T) := (tagged_exact (bankData (src i).bank) (ds i)
    (tags i) base o).trans (computed_fields _ P rule base _ (valid i) ok (a i) _)
  constructor
  · rintro ⟨o,all⟩
    have result (i) := (one i o).mp (all i _ rfl)
    refine ⟨fun i => (result i).1,?_⟩
    intro i j k same
    rw [← (result i).2,← (result j).2,atTag,atTag,same]
  rintro ⟨read,agree⟩
  let seen := fun z : Field × T => ∃ i, tags i z.1 = z.2
  letI : ∀ z, Decidable (seen z) := fun _ => Classical.propDecidable _
  let out : Ledger Amount T := fun z => if h : seen z then table P rule (src h.choose) z.1 else 0
  refine ⟨out,?_⟩
  intro i b hb
  change b = BookBankGap.input (bankData (src i).bank) at hb
  subst b
  refine (one i out).mpr ⟨read i,?_⟩
  funext k
  have yes : seen (k,tags i k) := ⟨i,rfl⟩
  exact (dif_pos yes).trans (agree _ i k yes.choose_spec)
end BankRevision
end Obligations.Audit.BookFill.Sparse
