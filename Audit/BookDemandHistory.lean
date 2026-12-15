import Audit.BookJointBasisTests
namespace Obligations.Audit.BookDemand
open PluralObligation
variable {n m : Nat}
open Account (ExternalEvent)
abbrev Ledger (n face : Nat) := Account (Exposure.solidaryDebtors (n := n) (face := face))
variable {face : Nat}

def cash : List (ExternalEvent n) → Nat
  | [] => 0
  | .satisfied _ k :: es => k + cash es
  | _ :: es => cash es

def need : List (ExternalEvent n) → Nat
  | [] => 0
  | .demand _ k :: es => max k (need es)
  | .judgment _ _ :: es => need es
  | .satisfied _ k :: es => k + need es

def positive : List (ExternalEvent n) → Prop
  | [] => True
  | .demand _ k :: es => 0 < k ∧ positive es
  | _ :: es => positive es

def stepOK (a : Ledger n face) : ExternalEvent n → Prop
  | .demand i k => 0 < k ∧ k ≤ a.claimAmount i
  | .judgment .. => True
  | .satisfied i k => a.creditable i k = k

def valid (a : Ledger n face) : List (ExternalEvent n) → Prop
  | [] => True
  | e :: es => stepOK a e ∧ valid (a.afterEvent e) es

def replay (a : Ledger n face) (es : List (ExternalEvent n)) :=
  es.foldl Account.afterEvent a

theorem paid (a : Ledger n face) (i : Fin n) (k : Nat) :
    (a.post i k).remaining = a.remaining - k := by
  have h := a.conserved i k
  simp [Account.creditable,Account.claimAmount] at h
  omega

theorem exact_threshold (a : Ledger n face) (es : List (ExternalEvent n)) :
    valid a es ↔ positive es ∧ need es ≤ a.remaining := by
  induction es generalizing a with
  | nil => simp [valid,positive,need]
  | cons e es ih =>
    cases e <;> simp only [valid,stepOK,ih,positive,need,Account.afterEvent,
      Account.claimAmount,Account.creditable,paid] <;> try omega
    all_goals simp [and_assoc,and_left_comm,and_comm,Nat.max_le] <;> intros <;> omega

theorem balance (a : Ledger n face) (es : List (ExternalEvent n)) :
    (replay a es).remaining = a.remaining - cash es := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih =>
    change (replay (a.afterEvent e) es).remaining = _
    cases e <;> simp only [ih,Account.afterEvent,cash,paid] <;> omega

theorem cash_bound (es : List (ExternalEvent n)) : cash es ≤ need es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => cases e <;> simp only [cash,need] <;> omega

theorem continuation (a : Ledger n face) (es : List (ExternalEvent n))
    (i : Fin n) (k : Nat) :
    valid a (es ++ [.demand i k]) ↔ valid a es ∧ 0 < k ∧ cash es + k ≤ a.remaining := by
  induction es generalizing a with
  | nil => simp [valid,stepOK,Account.claimAmount,cash]
  | cons e es ih =>
    rw [List.cons_append,valid,ih, valid.eq_2 a e es]
    cases e <;> simp only [cash,Account.afterEvent,paid,stepOK,Account.creditable,
      Account.claimAmount] <;> try omega
    all_goals simp [and_assoc] <;> intros <;> omega

end Obligations.Audit.BookDemand
