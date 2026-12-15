import Audit.BookOrderVoucherTotal
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers

variable [DecidableEq K]
def weight (f : K → Nat) (xs : List K) := addUp f (OrderAudit.distinct xs)

theorem split_weight (f : K → Nat) (x : K) (xs : List K) :
    weight f xs = (if x ∈ xs then f x else 0) +
      weight (fun y => if y = x then 0 else f y) xs := by
  unfold weight
  induction xs with
  | nil => simp [OrderAudit.distinct,addUp]
  | cons y ys ih =>
    rw [OrderAudit.distinct]
    by_cases h : y ∈ ys
    · rw [if_pos h,ih]
      by_cases e : x = y
      · subst x; simp [h]
      simp [e]
    rw [if_neg h,addUp,addUp,ih]
    by_cases e : x = y
    · subst x; simp [h]
    simp [e,Ne.symm e,Nat.add_left_comm]

theorem weight_ext (xs ys : List K) (eq : ∀ x, x ∈ xs ↔ x ∈ ys) (f : K → Nat) :
    weight f xs = weight f ys := by
  suffices aux : ∀ zs : List K, ∀ g : K → Nat, (∀ x ∈ xs, x ∉ zs → g x = 0) →
      weight g xs = weight g ys from aux xs f (fun _ m n => False.elim (n m))
  intro zs
  induction zs with
  | nil =>
    intro g h
    have zero (us : List K) (ok : ∀ u ∈ us, g u = 0) : addUp g us = 0 := by
      induction us with
      | nil => rfl
      | cons u us ih => rw [addUp,ok u (.head _),ih (fun _ m => ok _ (.tail _ m)),Nat.zero_add]
    exact (zero _ (fun u m => h u ((OrderAudit.member ..).mp m) (by simp))).trans
      (zero _ (fun u m => h u ((eq u).mpr ((OrderAudit.member ..).mp m)) (by simp))).symm
  | cons z zs ih =>
    intro g h
    rw [split_weight g z xs,split_weight g z ys]
    simp only [eq z]
    congr 1
    apply ih
    intro x m n
    split
    · rfl
    rename_i e
    exact h x m (by simp [e,n])

variable (face : DebtId → Nat) (docs : List (Voucher P)) (d : DebtId) (t : Moment)

def unmarked (rs : List (Record P)) (debt : DebtId) (atTime : Moment) :=
  weight Record.credit (rs.filter fun r => decide (r.key.1 = debt) && !atTime.before r.time)

theorem read_total (ok : clean face docs) :
    totalCredit docs d t = unmarked (docs.map Voucher.ref) d t := by
  have cut : (docs.map Voucher.ref).filter (fun r => decide (r.key.1 = d) && !t.before r.time) =
      (toDate docs d t).map Voucher.ref := by
    unfold toDate
    clear ok
    induction docs with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.filter_cons,ih]; split <;> rfl
  rw [unmarked,cut]
  change weight (fun x => x.ref.credit) (toDate docs d t) = _
  suffices aux : ∀ xs : List (Voucher P), (∀ x ∈ xs, x ∈ docs) →
      weight (fun x => x.ref.credit) xs = weight Record.credit (xs.map Voucher.ref) from
    aux _ (fun _ m => ((toDate_iff ..).mp m).1)
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
    intro sub
    specialize ih (fun _ m => sub _ (.tail _ m))
    have same : x.ref ∈ xs.map Voucher.ref ↔ x ∈ xs := by
      constructor
      · intro m
        obtain ⟨y,n,e⟩ := List.mem_map.mp m
        exact same_key face docs ok y x (sub _ (.tail _ n)) (sub _ (.head _))
          (congrArg Record.key e) ▸ n
      exact fun m => List.mem_map.mpr ⟨x,m,rfl⟩
    unfold weight at *
    simp only [List.map_cons,OrderAudit.distinct,same]
    split <;> simp only [addUp,ih]

theorem invariant (other : List (Voucher P)) (a : clean face docs) (b : clean face other)
    (same : ∀ r, r ∈ docs.map Voucher.ref ↔ r ∈ other.map Voucher.ref) :
    (domain face d).covered (throughDate (ledger docs) d t) =
      (domain face d).covered (throughDate (ledger other) d t) := by
  rw [← total_exact face docs d t a,← total_exact face other d t b,
    read_total face docs d t a,read_total face other d t b]
  apply weight_ext
  intro r
  simp only [List.mem_filter,same]

end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
