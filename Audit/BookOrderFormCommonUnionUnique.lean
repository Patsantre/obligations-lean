import Audit.BookOrderFormCommonMergeRun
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

variable {T : Type} (ls : List T) (x : T)

theorem singled : Events.unique ls = some x ↔ ls = [x] := by
  cases ls with
  | nil => simp [Events.unique]
  | cons y ys => cases ys <;> simp [Events.unique]

theorem selected (f : T → Bool) (h : Events.unique (ls.filter f) = some x) :
    x ∈ ls ∧ f x = true ∧ ∀ y ∈ ls, f y = true → y = x := by
  have eq := (singled ..).mp h
  have m : x ∈ ls.filter f := by rw [eq]; exact .head _
  refine ⟨(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,?_⟩
  intro y n a
  have p := List.mem_filter.mpr ⟨n,a⟩
  rw [eq] at p
  simpa using p

theorem single_filter [DecidableEq T] (f : T → Bool) (m : x ∈ ls) (a : f x = true)
    (one : ∀ y ∈ ls, f y = true → y = x) :
    Events.unique ((OrderAudit.distinct ls).filter f) = some x := by
  apply (singled ..).mpr
  induction ls with
  | nil => contradiction
  | cons y ys ih =>
    rw [OrderAudit.distinct]
    have tail := fun z (n : z ∈ ys) => one z (.tail _ n)
    split
    · rename_i h
      exact ih ((List.mem_cons.mp m).elim (fun e => e.symm ▸ h) id) tail
    rename_i h
    rw [List.filter_cons]
    split
    · rename_i hit
      have e := one y (.head _) hit
      subst y
      have empty : (OrderAudit.distinct ys).filter f = [] := by
        cases eq : (OrderAudit.distinct ys).filter f with
        | nil => rfl
        | cons z zs =>
          have k : z ∈ (OrderAudit.distinct ys).filter f := by rw [eq]; exact .head _
          obtain ⟨n,b⟩ := List.mem_filter.mp k
          have p := (OrderAudit.member ..).mp n
          exact False.elim (h ((tail z p b) ▸ p))
      rw [empty]
    rename_i no
    exact ih ((List.mem_cons.mp m).resolve_left (fun e => no (e ▸ a))) tail

end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
