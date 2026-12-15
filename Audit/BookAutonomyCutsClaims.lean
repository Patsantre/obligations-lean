import Audit.BookAutonomyCutsFile
namespace Obligations.Audit.BookAutonomyCuts
open IndependentGuarantee IndependentGuarantee.Independence BookPromiseCuts
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def fees : Security.Installments Nat Nat := ⟨102,0,2,1,0,[],rfl,[]⟩
def branch (x n : Nat) (r : RefundStatus) (f : Security.Installments Nat Nat) (u : Nat) :=
  (positions refund (dataAt x) (request refund n) transaction (fun _ => none) r f u 15).map
    Positions.onGuarantor

def stable (x n v : Nat) :=
  (∀ (refs : List Nat) (ev : Demand Nat Nat → Nat → Nat → Option Bool),
    ({price with relatedAgreements := refs}).claim {dataAt x with satisfies := ev}
      (request price n) 15 = .ok (obligation price v)) ∧
  (∀ (r : RefundStatus) (f : Security.Installments Nat Nat) (u : Nat),
    f.debtor = 0 → f.creditor = 2 → f.id = 102 →
    branch x n r f u = .ok (.ok (obligation refund v)))

theorem unaffected (x n : Nat) : stable x n (min (25-x) n) := by
  constructor
  · intro refs ev
    rw [BookAutonomy.unrelated price (dataAt x) (request price n) 15 refs ev
      (by simp [price])]
    exact (payment x n).1
  intro r f u a b h
  unfold branch
  rw [BookAutonomy.separate refund (dataAt x) (request refund n) transaction
    (fun _ => none) r .unresolved f fees u 7 15 a b h]
  exact congrArg (Except.ok (ε := Issue)) (payment x n).2

theorem injective (v w : Nat) (h : obligation price v = obligation price w) : v = w := by
  unfold obligation Money.paymentDuty at h
  split at h <;> split at h <;> simp_all

theorem stableExact (x n v : Nat) : stable x n v ↔ v = min (25-x) n := by
  constructor
  · intro h
    have a := h.1 [] (dataAt x).satisfies
    have b := (unaffected x n).1 [] (dataAt x).satisfies
    exact injective _ _ (Except.ok.inj (a.symm.trans b))
  rintro rfl
  exact unaffected x n

def conditioned : Terms Nat Nat := {price with requiredFacts := [8]}
theorem switch :
    price.claim (dataAt 0) (request price 20) 15 = .ok (obligation price 20) ∧
    conditioned.claim (dataAt 0) (request price 20) 15 = .error .conditionEvidence ∧
    conditioned.claim {dataAt 0 with satisfies := fun _ _ _ => some false}
      (request price 20) 15 = .ok none ∧
    conditioned.claim {dataAt 0 with satisfies := fun _ _ _ => some true}
      (request price 20) 15 = .ok (obligation price 20) ∧
    conditioned.claim (dataAt 25) (request price 20) 15 = .ok none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Obligations.Audit.BookAutonomyCuts
