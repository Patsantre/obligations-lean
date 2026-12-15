import Audit.BookOrderFormCommonUnionCalendarCourtPairs
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered

def flags (refs : List (Vouchers.Record P)) : Early := fun debt id =>
  refs.any fun r => decide (r.key = (debt,.inl id)) && r.early

variable (docs : List (Voucher P)) (face : DebtId → Nat)

theorem flag_at (ok : clean face docs) (v : Voucher P) (m : v ∈ docs)
    (d : DebtId) (k : Nat) (key : v.ref.key = (d,.inl k)) :
    flags (docs.map Voucher.ref) d k = v.ref.early := by
  apply Bool.eq_iff_iff.mpr
  simp only [flags,List.any_eq_true,List.mem_map,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨w,n,rfl⟩,e,b⟩
    exact (same_key face docs ok w v n m (e.trans key.symm)) ▸ b
  intro b
  exact ⟨v.ref,⟨v,m,rfl⟩,key,b⟩

variable (d : DebtId) (f : Early) (x : Lot)
def marked (rs : List (Vouchers.Record P)) :=
  ∃ r ∈ rs, r.key = (d,.inl x.id) ∧ r.early = f d x.id

theorem posted (b : Balances) (ls : List Lot) (m : x ∈ ls) :
    marked (P := P) d f x (Vouchers.proceeds d f b ls) := by
  induction ls generalizing b with
  | nil => contradiction
  | cons y ys ih =>
    rw [Vouchers.proceeds]
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨_,.head _,rfl,rfl⟩
    obtain ⟨r,n,h⟩ := ih (allocate b y.proceeds).remaining e
    exact ⟨r,.tail _ n,h⟩

theorem inSchedule (v : Input P) (t : Parsed P) (m : x ∈ t.data.lots) :
    marked v.debt f x (Vouchers.schedule f v t) := by
  unfold Vouchers.schedule
  dsimp only
  cases h : precedes v.debt f v.deal.effective x with
  | true =>
    obtain ⟨r,n,e⟩ := posted (P := P) v.debt f x (Summary.pool t.p t.data)
      (firstLots v.debt f v.deal.effective t.data.lots) (List.mem_filter.mpr ⟨m,h⟩)
    exact ⟨r,List.mem_append_of_mem_left _ n,e⟩
  | false =>
    let b := (allocate (Summary.pool t.p t.data)
      (total (firstLots v.debt f v.deal.effective t.data.lots))).remaining
    obtain ⟨r,n,e⟩ := posted (P := P) v.debt f x b
      (lastLots v.debt f v.deal.effective t.data.lots) (List.mem_filter.mpr ⟨m,by simp [h]⟩)
    exact ⟨r,List.mem_append_of_mem_right _ n,e⟩

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
