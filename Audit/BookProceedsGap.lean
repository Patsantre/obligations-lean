import Audit.BookProceedsJoint
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
variable (p : ConsecutivePayments Id P) (pool : Balances) (xs : List Lot)
  (m : Resale Id P) (entry : Nat) (cut : Moment) (g : DealFacts Id P)

namespace Reconstruction
local notation "A" => assignedValue (atDate pool xs m.effective) m
local notation "N" => Balances.surety (Distribution.remaining (splitAll pool xs))

def allocation (holder retained : Nat) :=
  holder ≤ (A).holderLeft ∧ retained ≤ (A).retainedLeft ∧ holder + retained = N

def lower := N - (A).retainedLeft
def upper := min N (A).holderLeft

theorem limits :
    lower pool xs m ≤ upper pool xs m := by
  have cap := before_le pool xs m.effective
  simp only [lower,upper,assignedValue]
  omega

theorem interval (holder : Nat) :
    (∃ retained, allocation pool xs m holder retained) ↔
      lower pool xs m ≤ holder ∧ holder ≤ upper pool xs m := by
  unfold allocation lower upper
  constructor
  · rintro ⟨retained,h⟩
    omega
  intro h
  exact ⟨N - holder,by omega⟩

theorem accounted (holder retained : Nat) (ok : allocation pool xs m holder retained) :
    ((A).holderLeft - holder) + ((A).retainedLeft - retained) +
      (atDate pool xs m.effective).toSurety = (splitAll pool xs).toSurety := by
  have before := (conserved pool (prior xs m.effective) ⟨none,.prohibited⟩).2.2.2
  have final := (conserved pool xs ⟨none,.prohibited⟩).2.2.2
  simp only [allocation,assignedValue,atDate] at ok ⊢
  omega

theorem gap_iff :
    lower pool xs m < upper pool xs m ↔
      0 < (A).holderLeft ∧ 0 < (A).retainedLeft ∧ 0 < N ∧
        N < (atDate pool xs m.effective).remaining.surety := by
  simp only [lower,upper,assignedValue]
  omega

theorem changed_iff (ok : ResaleOK p (splitAll pool xs) m entry cut)
    (apart : separated xs m.effective) :
    review pool xs m.effective = .changed ↔
      ¬ Witness ClaimTransferConsistency.model
        (assigned p (atDate pool xs m.effective) m) (assignedValue (splitAll pool xs) m) := by
  rw [transfer_exact p pool xs m entry cut ok]
  have no : ¬ (xs.any fun x => decide (x.sold = m.effective)) = true := by
    rw [List.any_eq_true]
    rintro ⟨x,hit,eq⟩
    exact apart x hit (of_decide_eq_true eq)
  unfold review
  rw [if_neg no]
  split
  · next h => exact iff_of_false (by intro bad; cases bad) (fun f => f h)
  next h => exact iff_of_true rfl h

end Reconstruction
end Obligations.Audit.BookFill.Sales
