import Audit.BookSalesLedger
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

structure Notice (Id : Type) where
  debt : Events.Debt Id
  paymentDay : Nat
  reported : Nat
  lot : Lot

def current (rows : List (Notice Id)) (debt : Events.Debt Id) (paid day : Nat) :=
  let known := rows.filter fun n => decide (n.debt = debt ∧ n.paymentDay = paid ∧ n.reported ≤ day)
  known.filter fun n => known.all fun m =>
    decide (m.lot.id ≠ n.lot.id ∨ m.reported ≤ n.reported)

theorem latest (rows : List (Notice Id)) (debt : Events.Debt Id) (paid day : Nat) (n : Notice Id) :
    n ∈ current rows debt paid day ↔
      (n ∈ rows ∧ n.debt = debt ∧ n.paymentDay = paid ∧ n.reported ≤ day) ∧
        ∀ m ∈ rows, m.debt = debt → m.paymentDay = paid → m.reported ≤ day →
          m.lot.id = n.lot.id → m.reported ≤ n.reported := by
  simp only [current,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1,fun m hm d p t eq => (h.2 m ⟨hm,d,p,t⟩).resolve_left (fun bad => bad eq)⟩
  rintro ⟨ok,top⟩
  refine ⟨ok,?_⟩
  rintro m ⟨hm,d,p,t⟩
  by_cases eq : m.lot.id = n.lot.id
  · exact .inr (top m hm d p t eq)
  exact .inl eq

def earlier (a b : Lot) := a.sold.before b.sold || (a.sold == b.sold && a.id ≤ b.id)

def put (x : Lot) : List Lot → List Lot
  | [] => [x]
  | y :: ys => if earlier x y then x :: y :: ys else y :: put x ys

def sort : List Lot → List Lot
  | [] => []
  | x :: xs => put x (sort xs)

theorem in_put (x y : Lot) (xs : List Lot) : y ∈ put x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons z zs ih =>
    rw [put]
    split
    · exact List.mem_cons
    simp only [List.mem_cons,ih]
    rw [← or_assoc,show y = z ∨ y = x ↔ y = x ∨ y = z from or_comm,or_assoc]

theorem sorted (xs : List Lot) : ordered (sort xs) := by
  have keep (x : Lot) (ys : List Lot) (ok : ordered ys) : ordered (put x ys) := by
    induction ys with
    | nil => simp [put,ordered]
    | cons y ys ih =>
      rw [put]
      obtain ⟨first,tail⟩ := ok
      split
      · next h =>
        have le : x.sold.day ≤ y.sold.day := by
          simp [earlier,Moment.before] at h
          rcases h with (lt|⟨eq,_⟩)|⟨eq,_⟩
          · omega
          · omega
          rw [eq]; exact Nat.le_refl _
        refine ⟨?_,first,tail⟩
        intro z hz
        exact (List.mem_cons.mp hz).elim (fun eq => eq.symm ▸ le)
          (fun hit => Nat.le_trans le (first z hit))
      next h =>
        have le : y.sold.day ≤ x.sold.day := by
          apply Nat.le_of_not_gt
          intro lt
          exact h (by simp [earlier,Moment.before,lt])
        refine ⟨?_,ih tail⟩
        intro z hz
        exact ((in_put x z ys).mp hz).elim (fun eq => eq.symm ▸ le) (first z)
  induction xs with
  | nil => trivial
  | cons x xs ih => exact keep x _ ih

end Obligations.Audit.BookFill.Sales
