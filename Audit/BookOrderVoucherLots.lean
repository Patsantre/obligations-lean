import Audit.BookOrderVoucherSet
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)

abbrev Early := DebtId → Nat → Bool
variable (d : DebtId) (early : Early)

def proceeds (b : Balances) : List Lot → List (Record P)
  | [] => []
  | x :: tail =>
    let part := allocate b x.proceeds
    ⟨(d,.inl x.id),x.sold,early d x.id,.lot,x.proceeds,part.toSurety,none⟩ ::
      proceeds part.remaining tail

def credits : List (Record P) → Nat
  | [] => 0
  | x :: xs => x.credit + credits xs

theorem proceeds_exact (b : Balances) (xs : List Lot) :
    credits (proceeds (P := P) d early b xs) = (allocate b (total xs)).toSurety := by
  induction xs generalizing b with
  | nil => simp [credits,proceeds,allocate,total]
  | cons x xs ih =>
    rw [proceeds,credits,ih,total,← successive]
    rfl

def precedes (t : Moment) := includeAt t (fun x => early d x.id)
def firstLots (t : Moment) (xs : List Lot) := xs.filter (precedes d early t)
def lastLots (t : Moment) (xs : List Lot) := xs.filter fun x => !precedes d early t x

theorem split_total (t : Moment) (xs : List Lot) :
    total (firstLots d early t xs) + total (lastLots d early t xs) = total xs := by
  unfold firstLots lastLots
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : precedes d early t x <;> simp [List.filter,h,total] <;> omega

def schedule (v : Input P) (t : Parsed P) :=
  let b := Summary.pool t.p t.data
  let pre := firstLots v.debt early v.deal.effective t.data.lots
  let post := lastLots v.debt early v.deal.effective t.data.lots
  proceeds (P := P) v.debt early b pre ++
    proceeds v.debt early (allocate b (total pre)).remaining post

theorem append_credits (xs ys : List (Record P)) :
    credits (xs ++ ys) = credits xs + credits ys := by
  induction xs with
  | nil => simp [credits]
  | cons x xs ih => simp [credits,ih,Nat.add_assoc]

theorem schedule_exact (v : Input P) (t : Parsed P) :
    credits (schedule early v t) = (allocate (Summary.pool t.p t.data) (total t.data.lots)).toSurety := by
  unfold schedule
  dsimp only
  rw [append_credits,proceeds_exact,proceeds_exact,
    ← split_total v.debt early v.deal.effective t.data.lots,← successive]
  rfl
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
