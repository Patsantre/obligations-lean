import Audit.BookOrderFormCommonUnionUnique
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
abbrev S := Events.Sale String
local instance : DecidableEq S := fun x y =>
  decidable_of_iff (sameSale x y = true) (sameSale_exact x y)
variable (d : DebtId) (t : Moment) (day : Nat) (s : S) (ls : List S)

def safeSale (v : S) := Events.available d t day v = true → v = s ∨ v.reported < s.reported
def compatibleSales := ∀ v ∈ ls, safeSale d t day s v

def winners :=
  let seen := ls.filter (Events.available d t day)
  seen.filter fun v => seen.all (fun w => decide (w.reported ≤ v.reported))

theorem winner (h : Events.unique (winners d t day ls) = some s) :
    s ∈ ls ∧ Events.available d t day s = true ∧ compatibleSales d t day s ls := by
  unfold winners at h
  obtain ⟨m,maximal,only⟩ := selected _ _ _ h
  obtain ⟨i,a⟩ := List.mem_filter.mp m
  refine ⟨i,a,?_⟩
  intro v n b
  have j := List.mem_filter.mpr ⟨n,b⟩
  have le := of_decide_eq_true (List.all_eq_true.mp maximal v j)
  by_cases lt : v.reported < s.reported
  · exact .inr lt
  left
  apply only v j
  apply List.all_eq_true.mpr
  intro w k
  have u := of_decide_eq_true (List.all_eq_true.mp maximal w k)
  exact decide_eq_true (by omega)

def sales := OrderAudit.distinct ls

theorem make_winner (m : s ∈ ls) (a : Events.available d t day s = true)
    (ok : compatibleSales d t day s ls) :
    Events.unique (winners d t day (sales ls)) = some s := by
  let seen := (sales ls).filter (Events.available d t day)
  let f := fun v : S => seen.all (fun w => decide (w.reported ≤ v.reported))
  have inSeen : s ∈ seen := List.mem_filter.mpr ⟨(OrderAudit.member ..).mpr m,a⟩
  have eq : winners d t day (sales ls) =
      (sales ls).filter (fun v => Events.available d t day v && f v) := by
    have both (xs : List S) : (xs.filter (Events.available d t day)).filter f =
        xs.filter (fun v => Events.available d t day v && f v) := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        cases h : Events.available d t day x <;> simp [List.filter_cons,h,ih]
    exact both _
  rw [eq]
  apply single_filter _ _ _ m
  · refine (Bool.and_eq_true ..).mpr ⟨a,List.all_eq_true.mpr ?_⟩
    intro w k
    obtain ⟨j,b⟩ := List.mem_filter.mp k
    apply decide_eq_true
    rcases ok w ((OrderAudit.member ..).mp j) b with rfl|lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt lt
  intro v n k
  obtain ⟨b,maximal⟩ := (Bool.and_eq_true ..).mp k
  have le := of_decide_eq_true (List.all_eq_true.mp maximal s inSeen)
  exact (ok v n b).resolve_right (by omega)

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
