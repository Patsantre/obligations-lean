import Audit.BookOrderVoucherSet
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline
namespace Slices.Vouchers
open Subsidiary (Portion)
open PortionPartitionConsistency
variable (face : DebtId → Nat) (docs : List (Voucher P)) (d : DebtId) (t : Moment)

def toDate := docs.filter fun v => decide (v.ref.key.1 = d) && !t.before v.ref.time

theorem toDate_iff (v : Voucher P) :
    v ∈ toDate docs d t ↔ v ∈ docs ∧ v.ref.key.1 = d ∧ t.before v.ref.time = false := by
  simp [toDate,List.mem_filter]

theorem hit_iff (v : Voucher P) (u : Nat) : touched v.spans u = true ↔ covers v u := by
  simp [touched,covers,List.any_eq_true,Portion.has]

theorem cut_exact (u : Nat) :
    touched (throughDate (ledger docs) d t) u = true ↔
      ∃ v ∈ toDate docs d t, touched v.spans u = true := by
  simp only [touched,throughDate,List.any_eq_true,List.mem_map,List.mem_filter,origin,
    toDate_iff,show ∀ x : Bool, (!x) = true ↔ x = false by intro x; cases x <;> decide]
  constructor
  · rintro ⟨_,⟨_,⟨⟨v,m,e,p,k,rfl⟩,h⟩,rfl⟩,a⟩
    exact ⟨v,⟨m,e,h⟩,p,k,a⟩
  rintro ⟨v,⟨m,e,h⟩,p,k,a⟩
  exact ⟨p,⟨asPosted v p,⟨⟨v,m,e,p,k,rfl⟩,h⟩,rfl⟩,a⟩

theorem sum_hit (xs : List (Voucher P)) (u : Nat)
    (one : ∀ v ∈ xs, ∀ w ∈ xs, touched v.spans u = true → touched w.spans u = true → v = w) :
    addUp (fun v => if touched v.spans u then 1 else 0) (OrderAudit.distinct xs) =
      if xs.any (fun v => touched v.spans u) then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    specialize ih (fun v m w n => one v (.tail _ m) w (.tail _ n))
    rw [OrderAudit.distinct,List.any_cons]
    split
    · rename_i h
      rw [ih]
      cases a : touched x.spans u with
      | false => rfl
      | true => rw [if_pos (List.any_eq_true.mpr ⟨x,h,a⟩)]; rfl
    rename_i h
    rw [addUp,ih]
    cases a : touched x.spans u with
    | false => simp
    | true =>
      have no : xs.any (fun v => touched v.spans u) ≠ true := by
        intro hit
        obtain ⟨v,m,b⟩ := List.any_eq_true.mp hit
        exact h ((one x (.head _) v (.tail _ m) a b).symm ▸ m)
      rw [if_neg no]; rfl
end Slices.Vouchers
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
