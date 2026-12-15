import Audit.BookOrderVoucherCut
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)
open PortionPartitionConsistency
variable (face : DebtId → Nat) (docs : List (Voucher P)) (d : DebtId) (t : Moment)

def statements := OrderAudit.distinct (toDate docs d t)
def totalCredit := addUp (fun v => v.ref.credit) (statements docs d t)

theorem oneAt (ok : clean face docs) (u : Nat) :
    addUp (fun v => if touched v.spans u then 1 else 0) (statements docs d t) =
      if touched (throughDate (ledger docs) d t) u then 1 else 0 := by
  have eq : (toDate docs d t).any (fun v => touched v.spans u) =
      touched (throughDate (ledger docs) d t) u := by
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true,cut_exact]
  rw [← eq,statements]
  apply sum_hit
  intro v m w n a b
  obtain ⟨i,e,_⟩ := (toDate_iff ..).mp m
  obtain ⟨j,f,_⟩ := (toDate_iff ..).mp n
  exact no_double face docs ok v w i j (e.trans f.symm) u
    ((hit_iff ..).mp a) ((hit_iff ..).mp b)

theorem summed (ok : clean face docs) (p : Portion) :
    addUp (fun v => p.covered v.spans) (statements docs d t) =
      p.covered (throughDate (ledger docs) d t) := by
  simp only [covered_exact]
  generalize p.hi-p.lo = n
  induction n with
  | zero =>
    generalize statements docs d t = xs
    induction xs <;> simp_all [unitSum,addUp]
  | succ n ih =>
    have plus (xs : List (Voucher P)) (f g : Voucher P → Nat) :
        addUp (fun v => f v + g v) xs = addUp f xs + addUp g xs := by
      induction xs with
      | nil => rfl
      | cons x xs h => simp only [addUp,h]; omega
    simp only [unitSum]
    rw [plus,ih]
    exact congrArg (Nat.add _) (oneAt face docs d t ok (p.lo+n))

theorem total_exact (ok : clean face docs) :
    totalCredit docs d t = (domain face d).covered (throughDate (ledger docs) d t) := by
  rw [totalCredit,← summed face docs d t ok]
  have eq (v) (m : v ∈ statements docs d t) : v.ref.credit = (domain face d).covered v.spans := by
    obtain ⟨n,e,_⟩ := (toDate_iff ..).mp ((OrderAudit.member ..).mp m)
    rw [← e]
    exact (ok.1 v n).2.1.symm
  generalize statements docs d t = xs at *
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [addUp,addUp,eq x (.head _),ih (fun _ m => eq _ (.tail _ m))]
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
