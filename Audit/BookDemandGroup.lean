import Audit.BookDemandOrder
namespace Obligations.Audit.BookDemand
open PluralObligation
open BookRemedies (Reorder)
open Account (ExternalEvent)
variable {n face : Nat}

def sendTo (who : List (Fin n)) (k : Nat) := who.map (fun i => ExternalEvent.demand i k)

theorem unchanged (a : Ledger n face) (who : List (Fin n)) (k : Nat) :
    replay a (sendTo who k) = a := by
  induction who with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem any_group (a : Ledger n face) (i : Fin n) (who : List (Fin n)) (k : Nat) :
    valid a (sendTo (i :: who) k) ↔ 0 < k ∧ k ≤ a.remaining := by
  induction who generalizing i with
  | nil => simp [sendTo,valid,stepOK,Account.claimAmount]
  | cons j who ih =>
    change ((0 < k ∧ k ≤ a.remaining) ∧ valid a (sendTo (j :: who) k)) ↔ _
    rw [ih,and_self]

theorem after_group (a : Ledger n face) (es : List (ExternalEvent n))
    (i : Fin n) (who : List (Fin n)) (k : Nat) :
    valid a (es ++ sendTo (i :: who) k) ↔ valid a es ∧ 0 < k ∧ k ≤ a.remaining - cash es := by
  induction es generalizing a with
  | nil => rw [List.nil_append,any_group]; simp [valid,cash]
  | cons e es ih =>
    rw [List.cons_append,valid,ih,valid.eq_2 a e es]
    cases e <;> simp [cash,Account.afterEvent,paid,and_assoc,Nat.sub_sub]

theorem split_amounts (a : Ledger n face) (xs : List (Fin n × Nat)) :
    valid a (xs.map (fun t => ExternalEvent.demand t.1 t.2)) ↔
      ∀ t ∈ xs, 0 < t.2 ∧ t.2 ≤ a.remaining := by
  induction xs with
  | nil => simp [valid]
  | cons t xs ih =>
    simp [valid,stepOK,Account.afterEvent,Account.claimAmount,ih]

theorem each_debtor (a : Ledger n face) (es : List (ExternalEvent n)) (i : Fin n) :
    (replay a es).claimAmount i = a.remaining - cash es := balance a es

theorem no_surplus (a : Ledger n face) (es : List (ExternalEvent n)) :
    (replay a es).remaining + cash es = a.remaining ↔ cash es ≤ a.remaining := by
  rw [balance]
  omega

end Obligations.Audit.BookDemand
