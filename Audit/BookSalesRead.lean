import Audit.BookSalesNotices
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

def once : List Lot → Bool
  | [] => true
  | x :: xs => (xs.all fun t => t.id != x.id) && once xs

def distinct : List Lot → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, y.id ≠ x.id) ∧ distinct xs

theorem once_exact (xs : List Lot) : once xs = true ↔ distinct xs := by
  induction xs with
  | nil => exact iff_of_true rfl trivial
  | cons x xs ih => simp only [once,distinct,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih]

theorem in_sort (x : Lot) (xs : List Lot) : x ∈ sort xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [sort,in_put,ih,List.mem_cons]

variable (rows : List (Notice Id)) (key : Events.Debt Id) (paid : Nat) (cut : Moment) (day : Nat)
def revisions := current rows key paid day
def admissible (n : Notice Id) := paid ≤ n.lot.sold.day ∧ n.lot.sold.day ≤ n.reported
def datedLots (xs : List (Notice Id)) := sort ((xs.filter fun n => !cut.before n.lot.sold).map Notice.lot)

def readLots :=
  let latestRows := revisions rows key paid day
  let allLots := latestRows.map Notice.lot
  if once allLots && latestRows.all (fun n => decide (paid ≤ n.lot.sold.day ∧ n.lot.sold.day ≤ n.reported))
    then some (datedLots cut latestRows) else none

theorem read_exact (xs : List Lot) :
    readLots rows key paid cut day = some xs ↔
      distinct ((current rows key paid day).map Notice.lot) ∧
      (∀ n ∈ current rows key paid day, admissible paid n) ∧
      datedLots cut (current rows key paid day) = xs := by
  simp only [readLots,revisions,Bool.and_eq_true,once_exact,List.all_eq_true,decide_eq_true_eq,admissible]
  split <;> rename_i condOk <;> simp only [Bool.and_eq_true,once_exact,List.all_eq_true,decide_eq_true_eq] at condOk
  · exact ⟨fun h => ⟨condOk.1,condOk.2,Option.some.inj h⟩,fun h => congrArg some h.2.2⟩
  exact ⟨(by intro h; cases h),fun h => False.elim (condOk ⟨h.1,h.2.1⟩)⟩

theorem read_sound (xs : List Lot) (h : readLots rows key paid cut day = some xs) :
    ordered xs ∧ ∀ x ∈ xs, ∃ n ∈ current rows key paid day,
      n.lot = x ∧ paid ≤ x.sold.day ∧ x.sold.day ≤ n.reported ∧ n.reported ≤ day ∧
      cut.before x.sold = false := by
  obtain ⟨_,valid,rfl⟩ := (read_exact ..).mp h
  refine ⟨sorted _,?_⟩
  intro x mem
  obtain ⟨n,hit,rfl⟩ := List.mem_map.mp ((in_sort ..).mp mem)
  obtain ⟨top,time⟩ := List.mem_filter.mp hit
  exact ⟨n,top,rfl,(valid n top).1,(valid n top).2,((latest ..).mp top).1.2.2.2,
    by simpa using time⟩

end Obligations.Audit.BookFill.Sales
