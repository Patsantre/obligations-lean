import Audit.RecipientConsistency
import Audit.JointComposition
namespace Obligations.Audit.BookReceipt
open Consistency Composition

open ProperRecipient RecipientPayment RecipientConsistency PaymentAllocation

/-- Все признаки означают уже установленное отступление от общего порядка. -/
structure Exceptions where
  agreement : Bool
  custom : Bool
  nature : Bool

def general (e : Exceptions) := !(e.agreement || e.custom || e.nature)

theorem proof_right (e : Exceptions) :
    general e = true ↔ e.agreement = false ∧ e.custom = false ∧ e.nature = false := by
  simp [general,and_assoc]

variable (p : Presentation) (day : Nat)

theorem special :
    p.mayAskForNotarialProofUnder312_2 day = true ↔
      p.basis = .simplePaperFromAgent ∧ p.procedure = .statutory ∧
      byDay p.confirmedByCreditorOn day = false ∧ byDay p.notarizedPowerShownOn day = false := by
  cases b : p.basis <;> cases h : p.procedure <;>
    simp [Presentation.mayAskForNotarialProofUnder312_2,Presentation.awaitingAuthority,b,h]

theorem identity_only (basis : p.basis = .paperDirectFromCreditor ∨
    p.basis = .authorizedInContract ∨ p.basis = .creditorInPerson) :
    p.mayAskForNotarialProofUnder312_2 day = false ∧
    (p.proofOutstanding day = true ↔ p.generalProofRight = true ∧ byDay p.identityProvedOn day = false) := by
  rcases basis with b|b|b <;> simp [Presentation.mayAskForNotarialProofUnder312_2,
    Presentation.proofOutstanding,Presentation.awaitingAuthority,b]

theorem delivered (date : Option Nat) {a b : Nat} (le : a ≤ b) :
    byDay date a = true → byDay date b = true := by
  cases date <;> simp [byDay]
  exact fun h => Nat.le_trans h le

theorem once_proved {a b : Nat} (le : a ≤ b) (done : p.proofOutstanding a = false) :
    p.proofOutstanding b = false := by
  have grow (d : Option Nat) : byDay d b = false → byDay d a = false := by
    intro hn
    exact Bool.eq_false_iff.mpr (fun h => by cases hn.symm.trans (delivered d le h))
  have pair : (byDay p.confirmedByCreditorOn a = false → byDay p.notarizedPowerShownOn a = true) →
      (byDay p.confirmedByCreditorOn b = false → byDay p.notarizedPowerShownOn b = true) :=
    fun f h => delivered _ le (f (grow _ h))
  have idn := delivered p.identityProvedOn le
  have channel := delivered p.agreedConfirmationOn le
  cases bt : p.basis <;> cases pr : p.procedure <;>
    simp [Presentation.proofOutstanding,Presentation.awaitingAuthority,bt,pr] at done ⊢
  all_goals first
    | exact fun h => idn (done h)
    | exact fun h => ⟨idn (done h).1,pair (done h).2⟩
    | exact ⟨pair done.1,fun h => idn (done.2 h)⟩
    | exact ⟨channel done.1,fun h => idn (done.2 h)⟩

variable {K P I : Type} {s : Sales K P I} {t : Tender s} (h : History t)

theorem wait_interval {a b c : Nat} (ab : a ≤ b) (bc : b ≤ c)
    (left : waiting h a = true) (right : waiting h c = true) : waiting h b = true := by
  simp only [waiting,Presentation.waitExcused,Bool.and_eq_true,decide_eq_true_eq] at *
  refine ⟨Nat.lt_of_le_of_lt bc right.1,⟨left.2.1.1,delivered _ ab left.2.1.2⟩,?_⟩
  cases e : t.proof.proofOutstanding b
  · cases (once_proved t.proof bc e).symm.trans right.2.2
  · rfl

end Obligations.Audit.BookReceipt
