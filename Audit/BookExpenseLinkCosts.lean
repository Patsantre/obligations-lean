import Audit.BookExpenseLinkLedger
import Audit.BookExpenseLinkProof
namespace Obligations.Audit.BookExpenseLink
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L over award2 check2)
open BookBankGap (actual)
open BookBeneficiary (Point assigned)
open BookUnified (burden contribution ledger105)
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

def extra (x : Nat) : Causation → Option Nat
  | .attributable .unjustifiedDemand => some x
  | .unresolved => if x = 0 then some 0 else none
  | _ => some 0

def settled (d : Int) (x : Nat) (c : Causation) (bank principal : Nat) :=
  evaluate (some (split d)) x c = .ok (split d,some 30,bank,principal)

theorem cost_iff (d : Int) (h : 0 ≤ d ∧ d ≤ 30) (x : Nat)
    (c : Causation) (b p : Nat) :
    settled d x c b p ↔ b = d.toNat ∧ ∃ e, extra x c = some e ∧ p = burden d + e := by
  have hs := allocated d h
  obtain ⟨hb,hp,_,_⟩ := amounts d h
  unfold settled
  cases c with
  | attributable cause =>
    cases cause with
    | unjustifiedDemand =>
      rw [attached _ hs]
      simp [extra,hb,hp,eq_comm]
    | unreliableAnnex =>
      rw [otherBasis _ hs]
      simp [extra,hb,hp,eq_comm]
  | unrelated =>
    rw [unrelated _ hs]
    simp [extra,hb,hp,eq_comm]
  | unresolved =>
    cases x with
    | zero =>
      rw [zeroUnknown _ hs]
      simp [extra,hb,hp,eq_comm]
    | succ n =>
      rw [unknownCause _ hs n]
      simp [extra]

theorem conserved (d : Int) (h : 0 ≤ d ∧ d ≤ 30) (x : Nat)
    (c : Causation) (b p : Nat) (ok : settled d x c b p) :
    ∃ e, extra x c = some e ∧ b + p = 50 + e := by
  obtain ⟨rfl,e,he,rfl⟩ := (cost_iff d h x c b p).mp ok
  obtain ⟨hb,hp,_,sum⟩ := amounts d h
  exact ⟨e,he,by omega⟩

end Obligations.Audit.BookExpenseLink
