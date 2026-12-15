import Audit.BookSubrogationPlea
namespace Obligations.Audit.BookSubrogation
open Surety BookFill.Sales
variable {K P : Type} [DecidableEq K] [DecidableEq P]

open RecipientPayment Security

def timely (f : RecoveryFile K P) :=
  ∀ d, totalBy f.returnedToSurety d ≤ f.paid d

def checkReturns (f : RecoveryFile K P) :=
  f.returnedToSurety.all fun r => decide (totalBy f.returnedToSurety r.day ≤ f.paid r.day)

theorem monotone (f : RecoveryFile K P) (d : Nat) : f.paid d ≤ f.paid (d+1) := by
  let pred := fun r : Receipt K => decide (r.debt = f.loan.id) && decide (r.under = some f.terms.id)
  let step := fun (t x : Nat) (r : Receipt K) => if r.day ≤ t && pred r then x+r.amount else x
  suffices ∀ (l : List (Receipt K)) (a b : Nat), a ≤ b →
      l.foldl (step d) a ≤ l.foldl (step (d+1)) b from this f.journal 0 0 (Nat.le_refl _)
  intro l
  induction l with
  | nil => exact fun _ _ h => h
  | cons r _ ih =>
    intro a b h
    apply ih
    simp [step]
    split <;> split <;> simp_all <;> omega

theorem no_entry (l : List AmountOnDay) (d : Nat) (h : ∀ r ∈ l, r.day ≠ d) :
    totalBy l d = if d = 0 then 0 else totalBy l (d-1) := by
  let step := fun (t x : Nat) (r : AmountOnDay) => if r.day ≤ t then x+r.amount else x
  suffices ∀ a, l.foldl (step d) a = if d = 0 then a else l.foldl (step (d-1)) a from this 0
  induction l with
  | nil => simp
  | cons r rs ih =>
    intro a
    have e := h r (by simp)
    rw [List.foldl,ih (fun s m => h s (by simp [m])),List.foldl]
    by_cases z : d = 0
    · simp [z,step,show ¬r.day ≤ 0 by omega]
    have eq : r.day ≤ d ↔ r.day ≤ d-1 := by omega
    simp [step,z,eq]

theorem prefix_iff (f : RecoveryFile K P) : timely f ↔ checkReturns f = true := by
  simp only [timely,checkReturns,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h r _ => h r.day
  intro h d
  induction d with
  | zero =>
    by_cases e : ∃ r ∈ f.returnedToSurety, r.day = 0
    · obtain ⟨r,m,eq⟩ := e
      rw [← eq]; exact h r m
    rw [no_entry _ _ (fun r m eq => e ⟨r,m,eq⟩)]
    simp
  | succ d ih =>
    by_cases e : ∃ r ∈ f.returnedToSurety, r.day = d+1
    · obtain ⟨r,m,eq⟩ := e
      rw [← eq]; exact h r m
    rw [no_entry _ _ (fun r m eq => e ⟨r,m,eq⟩)]
    simpa using Nat.le_trans ih (monotone f d)

theorem accounted (f : RecoveryFile K P) : checkReturns f = true ↔
    ∀ d, f.unreimbursed d + totalBy f.returnedToSurety d = f.paid d := by
  rw [← prefix_iff]
  unfold timely RecoveryFile.unreimbursed
  exact forall_congr' (fun d => by omega)

end Obligations.Audit.BookSubrogation
