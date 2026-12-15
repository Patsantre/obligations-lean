import Audit.BookGuarantorDates
namespace Obligations.Audit.BookGuarantor
open Surety
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open PluralObligation
variable {n : Nat}

def underCap (t : Terms K P) (day : Nat) (rs : List (Receipt K)) (x : Nat) :=
  ∀ c, t.totalPaymentLimit = some c → x ≤ c - received rs day (fun r => r.under = some t.id)

def bounded (t : Terms K P) (day : Nat) (rs : List (Receipt K)) (gross : Nat) :=
  (t.remainingLimit day rs).elim gross (min gross)

theorem one_limit (t : Terms K P) (day : Nat) (rs : List (Receipt K))
    (openings : Fin n → Nat) (target : Nat) :
    (∃ x : Fin n → Nat, (∀ i, x i ≤ openings i) ∧ underCap t day rs (sumMembers n x) ∧
        sumMembers n x = target) ↔ target ≤ bounded t day rs (sumMembers n openings) := by
  have cap (v : Nat) : v ≤ bounded t day rs (sumMembers n openings) ↔
      v ≤ sumMembers n openings ∧ underCap t day rs v := by
    cases e : t.totalPaymentLimit <;>
      simp [bounded,Terms.remainingLimit,e,underCap,Nat.le_min]
  rw [cap]
  constructor
  · rintro ⟨x,h,g,rfl⟩
    exact ⟨RecourseAllocation.sum_le _ _ h,g⟩
  rintro ⟨l,c⟩
  obtain ⟨a,b⟩ := BookMatrix.fill_spec openings target
  rw [Nat.min_eq_left l] at b
  exact ⟨_,a,b.symm ▸ c,b⟩

theorem overstatement (t : Terms K P) (day : Nat) (rs : List (Receipt K))
    (a b k : Nat) (cap : t.remainingLimit day rs = some k) :
    bounded t day rs a + bounded t day rs b - bounded t day rs (a+b) =
      min (min a b) (min k (a+b-k)) := by
  simp [bounded,cap]
  omega

theorem paydown (t : Terms K P) (day : Nat) (rs : List (Receipt K)) (r : Receipt K)
    (gross : Nat) (date : r.day ≤ day) (same : r.under = some t.id) :
    bounded t day (rs ++ [r]) (gross-r.amount) = bounded t day rs gross - r.amount := by
  cases e : t.totalPaymentLimit <;>
    simp [bounded,Terms.remainingLimit,e,received,List.foldl_append,date,same] <;> omega

end Obligations.Audit.BookGuarantor
