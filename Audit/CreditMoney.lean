import Audit.PaymentDischargeConsistency

namespace Obligations.Audit.CreditMoney
open PaymentAllocation PaymentConsistency PaymentDischargeConsistency Consistency
open Surety (Moment)

def assessment (t : Moment) (capacity cash other : Nat) : Assessment History Unit :=
  ⟨⟨⟨capacity,other⟩,cash,.only .first⟩,t,t,()⟩

def result (credited remaining unused other : Nat) : Amounts × (Account → Nat) :=
  (⟨credited,0⟩,fun
    | .debt .first => remaining
    | .debt .second => other
    | .unapplied => unused)

theorem valid (t : Moment) (capacity cash other : Nat) : settlement.admissible (assessment t capacity cash other) := by
  refine ⟨by simp [assessment,Moment.before],?_⟩
  change History.feasible ⟨⟨capacity,other⟩,min cash capacity,.only .first⟩
  exact ⟨Nat.le_trans (Nat.min_le_right ..) (Nat.le_add_right ..),Nat.min_le_right ..⟩

theorem canonical (t : Moment) (capacity cash other : Nat) :
    Composition.Witness combined (assessment t capacity cash other)
      (result (min cash capacity) (capacity - min cash capacity) (cash - min cash capacity) other) := by
  obtain ⟨⟨s,o⟩,w,h⟩ := combined_covers_payment _ (valid t capacity cash other)
  have snd : s.second = 0 := w.1.1.2.2.2
  have tot : s.first + s.second = min cash capacity := w.1.1.2.2.1
  have one : o (.debt .first) + s.first = capacity := h.1 .first
  have two : o (.debt .second) + s.second = other := h.1 .second
  have last : o .unapplied + (s.first + s.second) = cash := h.2
  have eq : (s,o) = result (min cash capacity) (capacity - min cash capacity)
      (cash - min cash capacity) other := by
    apply Prod.ext
    · cases s; simp_all [result]
    · funext i
      cases i with
      | debt side => cases side <;> simp only [result] <;> omega
      | unapplied => simp only [result]; omega
  rw [← eq]
  exact w

theorem common_iff (t : Moment) (capacity cash other credited remaining unused : Nat)
    (cap : remaining + credited = capacity) (mass : credited + unused = cash) :
    Composition.Witness combined (assessment t capacity cash other)
      (result credited remaining unused other) ↔ remaining = 0 ∨ unused = 0 := by
  have w := canonical t capacity cash other
  constructor
  · intro h
    have e : credited = min cash capacity :=
      congrArg (fun x : Amounts × (Account → Nat) => x.1.first) (combined_outcome_unique _ h.1 w.1)
    omega
  intro h
  rw [show min cash capacity = credited by omega,show capacity - credited = remaining by omega,
    show cash - credited = unused by omega] at w
  exact w

end Obligations.Audit.CreditMoney
