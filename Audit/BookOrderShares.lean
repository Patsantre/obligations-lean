import Audit.BookOrderBalance
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

/-- Only the two balances and the payment total constrain this reconstruction. -/
def fits (v : ClaimTransferConsistency.Result P) (paid buyer : Nat) :=
  ∃ seller, buyer + seller = paid ∧ buyer ≤ v.holderLeft ∧ seller ≤ v.retainedLeft

theorem range_exact (v : ClaimTransferConsistency.Result P) (paid buyer : Nat) :
    fits v paid buyer ↔ paid - v.retainedLeft ≤ buyer ∧ buyer ≤ min paid v.holderLeft := by
  constructor
  · rintro ⟨seller,e,h,k⟩
    omega
  intro h
  exact ⟨paid - buyer,by omega,by omega,by omega⟩

theorem extremes (d : Distribution) (m : Resale String P) (xs : List Lot) :
    let v := assignedValue d m
    let paid := (splitAll d.remaining xs).toSurety
    fits v paid (paid - v.retainedLeft) ∧ fits v paid (min paid v.holderLeft) ∧
    ((∀ x y, fits v paid x → fits v paid y → x = y) ↔
      paid = 0 ∨ m.quantity = 0 ∨ d.remaining.surety ≤ m.quantity ∨ paid = d.remaining.surety) := by
  simp only [range_exact,assignedValue,split_exact,allocate]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    specialize h _ _ ⟨Nat.le_refl _,by omega⟩ ⟨by omega,Nat.le_refl _⟩
    omega
  intro h x y hx hy
  omega

theorem unique_payment (p : ConsecutivePayments String P) (d : Distribution)
    (m : Resale String P) (onDay : Nat) (cut : Moment) (valid : ResaleOK p d m onDay cut)
    (v : ClaimTransferConsistency.Result P)
    (w : Witness ClaimTransferConsistency.model (assigned p d m) v) (xs : List Lot) :
    let paid := (splitAll d.remaining xs).toSurety
    (∀ x y, fits v paid x → fits v paid y → x = y) ↔
      paid = 0 ∨ d.remaining.surety ≤ m.quantity ∨ paid = d.remaining.surety := by
  rw [(assignment_exact p d m onDay cut valid v).mp w]
  simp only [(extremes d m xs).2.2, Nat.ne_of_gt valid.portion, false_or]

example : fits (P := String) ⟨"Б",60,40,0,0⟩ 50 10 ∧
    fits (P := String) ⟨"Б",60,40,0,0⟩ 50 50 ∧
    ¬fits (P := String) ⟨"Б",60,40,0,0⟩ 50 9 := by
  simp only [range_exact]
  decide
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
