import Audit.BookCoverage
import Audit.CoverageMultiplicity

namespace Obligations.Audit.BookGrowth
open ConfirmedCoverage PortionPartitionConsistency CoverageMultiplicity
open Surety (Moment)
open Subsidiary (Portion)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def added (face : Nat) (prior after : List Portion) :=
  unitSum (fun u => if after.any (·.has u) && !prior.any (·.has u) then 1 else 0) 0 face

theorem count (face : Nat) (prior after : List Portion)
    (keep : ∀ p ∈ prior, p ∈ after) :
    net face after = net face prior + added face prior after := by
  simp only [net,covered_exact,Nat.sub_zero,added]
  induction face with
  | zero => rfl
  | succ n ih =>
    rw [unitSum,unitSum,unitSum,ih]
    simp only [Nat.zero_add]
    cases a : prior.any (·.has n) with
    | false => simp; omega
    | true =>
      obtain ⟨p,m,h⟩ := List.any_eq_true.mp a
      have yes : after.any (·.has n) = true := List.any_eq_true.mpr ⟨p,keep p m,h⟩
      simp [yes]; omega

theorem preserve (book : Discharge.Book K P) (k : Discharge.Target K P)
    (d : Discharge.Duty K P) (cut seen : Moment) (c : Delay.Case K P)
    (found : book.findDuty k = .ok d) (read : book.history k cut seen = .ok c) :
    ∀ p ∈ closed d.case cut seen, p ∈ closed c cut seen := by
  obtain ⟨stay,frame⟩ := book.history_preserves_facts k d cut seen c found read
  intro p mem
  obtain ⟨e,m,⟨ref,when,known⟩,rfl⟩ := (member _ _ _ _).mp mem
  exact (member _ _ _ _).mpr ⟨e,stay e m (by simp [known]),⟨by rw [frame]; exact ref,when,known⟩,rfl⟩

end Obligations.Audit.BookGrowth
