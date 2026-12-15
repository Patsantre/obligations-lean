import Audit.BookSparseBankMinimal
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

def fragment : Fragment Field Amount Unit sarbash where
  I := Bool
  C := Unit
  E := Unit
  H := Unit
  refs := BookBankGap.refs c
  plan := BookBankGap.plan c (some d)
  scope := fun b => b = BookBankGap.input c
  localOK := by
    rintro _ rfl
    exact BookBankGap.valid _ _ _
  tag := fun _ _ => ()

def plans (_ : Unit) := fragment c d

theorem project (g : Question → Reply) (o : Ledger Amount Unit) :
    runs (plans c d) g o ↔ ∀ i, agrees (rows c d i) g (fun k => o (k,())) := by
  constructor
  · intro run i
    have agree := (explain_exact _ _ _ _ (show (plans c d ()).scope (BookBankGap.input c) from rfl)).mp
      (run () _ rfl) i rfl
    obtain ⟨x,w,e,ext⟩ := agree
    cases i <;> exact ⟨x,w,e,(stamped ..).mp ext⟩
  intro all i b hb
  change b = BookBankGap.input c at hb
  subst b
  apply (explain_exact (plans c d i) (BookBankGap.input c) o g rfl).mpr
  intro j _
  change Bool at j
  obtain ⟨x,w,e,ext⟩ := all j
  cases j <;> exact ⟨x,w,e,(stamped ..).mpr ext⟩

theorem transfer (required : Question → Prop) (base : Question → Reply) :
    joined (plans c d) required base ↔ unified (rows c d) required base := by
  constructor
  · rintro ⟨g,o,safe,keep,all⟩
    exact ⟨g,_,safe,keep,fun i _ => (project c d g o).mp all i⟩
  rintro ⟨g,o,safe,keep,all⟩
  exact ⟨g,fun z => o z.1,safe,keep,(project ..).mpr fun i => all i trivial⟩
end BankRevision
end Obligations.Audit.BookFill.Sparse
