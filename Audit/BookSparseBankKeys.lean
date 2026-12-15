import Audit.BookSparseBankAll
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

abbrev Key := Assessment GuaranteeLossConsistency.History Unit ⊕ Assessment Account Unit

def key (s : Origin.Source P sarbash) : Field → Key
  | .bank | .principal | .surety => .inl (losses (bankData s.bank))
  | .gross | .balance => .inr (charges (bankData s.bank))

theorem same_loss (i j : I) (same : losses (bankData (src i).bank) = losses (bankData (src j).bank)) :
    distribute (bankData (src i).bank) (Versions.share (src i) R) =
      distribute (bankData (src j).bank) (Versions.share (src j) R) := by
  have eq : Versions.bankFacts src i = Versions.bankFacts src j := by
    unfold Versions.bankFacts
    rw [(src i).describes.source,(src j).describes.source]
    exact congrArg (fun b => (⟨bank20,PUnit.unit,b⟩ : Question)) same
  obtain ⟨l,u⟩ := bounds_by_input src i j eq
  have amount : Versions.share (src i) R = Versions.share (src j) R := by
    change min (BookBankGap.hi (docs (src i)).bank)
      (max (BookBankGap.lo (docs (src i)).bank) (rule.bank (Versions.bankFacts src i))) = _
    change BookBankGap.lo (docs (src i)).bank = BookBankGap.lo (docs (src j)).bank at l
    change BookBankGap.hi (docs (src i)).bank = BookBankGap.hi (docs (src j)).bank at u
    rw [l,u,eq]
    rfl
  have history : (bankData (src i).bank).loss = (bankData (src j).bank).loss :=
    congrArg Assessment.history same
  unfold distribute
  rw [amount,history]

theorem same_charge (i j : I) (same : charges (bankData (src i).bank) = charges (bankData (src j).bank)) :
    fee (src i) = fee (src j) := by
  apply fee_by_input src i j
  rw [(src i).fee,(src j).fee]
  exact congrArg (fun b => (⟨bank22,PUnit.unit,b⟩ : Question)) same

theorem natural :
    matching P rule src ds (key P ∘ src) ↔ ∀ i, ds i = net P rule (src i) := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  intro i j k e
  cases k <;> simp only [Function.comp_apply,key,Sum.inl.injEq,Sum.inr.injEq] at e
  all_goals first
    | simp only [table,same_loss P rule src i j e,BookBankGap.sheet]
    | simp only [table,same_charge P src i j e,BookBankGap.sheet]
end BankRevision
end Obligations.Audit.BookFill.Sparse
