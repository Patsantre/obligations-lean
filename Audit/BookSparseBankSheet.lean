import Audit.BookSparseBankOriginalExact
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
variable {T : Type} (tag : Field → T)
def tagged : Fragment Field Amount T sarbash where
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
  tag := fun _ => tag

theorem tagged_exact (g : Question → Reply) (o : Ledger Amount T) :
    explains (tagged c d tag) (BookBankGap.input c) o g ↔
      ∀ i, agrees (rows c d i) g (atTag o tag) := by
  rw [explain_exact _ _ _ _ (show (tagged c d tag).scope (BookBankGap.input c) from rfl)]
  constructor
  · intro run i
    obtain ⟨x,w,e,ext⟩ := run i rfl
    cases i <;> exact ⟨x,w,e,(stamped ..).mp ext⟩
  intro i j _
  change Bool at j
  obtain ⟨x,w,e,ext⟩ := i j
  cases j <;> exact ⟨x,w,e,(stamped ..).mpr ext⟩

def stated (x : Shares) (v : Nat × Nat) (o : Field → Int) :=
  (x.bank : Int) - v.2 = d ∧ o = BookBankGap.sheet x v

theorem fields (g : Question → Reply) (ok : sound g)
    (x : Shares) (v : Nat × Nat)
    (a : g (lossQ c) = put (lossQ c) x) (b : g (chargeQ c) = put (chargeQ c) v)
    (o : Field → Int) :
    (∀ i, agrees (rows c d i) g o) ↔ stated d x v o := by
  constructor
  · intro all
    obtain ⟨y,_,l,left⟩ := all false
    obtain ⟨w,_,r,right⟩ := all true
    cases put_inj (a.symm.trans l)
    cases put_inj (b.symm.trans r)
    have h : o .bank = x.bank := left .bank _ rfl
    have e : o .bank = d + (v.2 : Int) := right .bank _ rfl
    refine ⟨by omega,?_⟩
    funext k
    cases k
    · exact h
    · exact left .principal _ rfl
    · exact left .surety _ rfl
    · exact right .gross _ rfl
    exact right .balance _ rfl
  rintro ⟨eq,rfl⟩ (_|_)
  · obtain ⟨z,w,h⟩ := ok (lossQ c) c.admissible
    cases put_inj (a.symm.trans h)
    refine ⟨_,w,a,?_⟩
    rintro (_|_|_|_|_) z h <;> first | exact Option.some.inj h | cases h
  obtain ⟨z,w,h⟩ := ok (chargeQ c) (by trivial)
  cases put_inj (b.symm.trans h)
  refine ⟨_,w,b,?_⟩
  rintro (_|_|_|_|_) z h
  · change some (d + (v.2 : Int)) = some z at h
    change (x.bank : Int) = z
    rw [← Option.some.inj h]
    omega
  all_goals first | exact Option.some.inj h | cases h
end BankRevision
end Obligations.Audit.BookFill.Sparse
