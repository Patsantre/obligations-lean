import Audit.BookSiteTender
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

variable (b : Book s B L) (day : Nat) (i : Side)

/-- Параметр включения применяется только к строкам с пробелом.
Он проверяет устойчивость по суммам на один срез. -/
def amount (choose : Entry K B L → Bool) (x : Entry K B L) :=
  if x.side = i ∧ legalDay x.wire b.reading = none ∧ choose x then x.amount
  else contribution b day x i

def sum (choose : Entry K B L → Bool) : List (Entry K B L) → Nat
  | [] => 0
  | x::xs => amount b day i choose x + sum choose xs

def lower := paid b day i b.rows
def upper := sum b day i (fun _ => true) b.rows

theorem base (xs : List (Entry K B L)) :
    sum b day i (fun _ => false) xs = paid b day i xs := by
  induction xs <;> simp_all [sum,paid,amount]

theorem bounds (xs : List (Entry K B L)) (choose : Entry K B L → Bool) :
    paid b day i xs ≤ sum b day i choose xs ∧ sum b day i choose xs ≤ sum b day i (fun _ => true) xs := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [sum,paid]
    by_cases h : x.side = i ∧ legalDay x.wire b.reading = none
    · have z : contribution b day x i = 0 := by simp [contribution,h.1,h.2]
      cases e : choose x <;> simp [amount,h.1,h.2,e,z] <;> omega
    by_cases eq : x.side = i
    · have k : legalDay x.wire b.reading ≠ none := fun bad => h ⟨eq,bad⟩
      simp [amount,k,ih] <;> omega
    simp [amount,eq,ih] <;> omega

def uncertain (x : Entry K B L) :=
  x.side = i ∧ x.wire.payerBank = x.wire.creditorBank ∧ b.reading = .sarbash ∧ 0 < x.amount

theorem spread (xs : List (Entry K B L)) :
    paid b day i xs < sum b day i (fun _ => true) xs ↔ ∃ x ∈ xs, uncertain b i x := by
  induction xs with
  | nil => simp [paid,sum]
  | cons x xs ih =>
    simp only [paid,sum,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    have le : paid b day i xs ≤ sum b day i (fun _ => true) xs := by
      have h := bounds b day i xs (fun _ => true)
      exact h.1
    rw [← ih]
    cases r : b.reading <;> by_cases who : x.side = i <;>
      by_cases same : x.wire.payerBank = x.wire.creditorBank <;>
      simp [amount,uncertain,contribution,r,legalDay,who,same] <;> omega

end Obligations.Audit.BookSite
