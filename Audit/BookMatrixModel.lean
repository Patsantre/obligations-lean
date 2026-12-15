import Audit.BookMatrixGroup
import Audit.BookMatrixJournal
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

open Consistency Composition

structure Data (n m : Nat) where
  debts : Vector n
  claims : Vector m
  paid : Matrix n m

inductive Question (n m : Nat) where
  | debtor (i : Fin n)
  | creditor (j : Fin m)
  | pair (i : Fin n) (j : Fin m)

def rows (d : Data n m) := net d.debts (debits d.paid)
def cols (d : Data n m) := net d.claims (receipts d.paid)
def lower (d : Data n m) (i : Fin n) (j : Fin m) :=
  rows d i + cols d j - sumMembers n (rows d)
def upper (d : Data n m) (i : Fin n) (j : Fin m) := min (rows d i) (cols d j)

def model : Model (Data n m) Unit Unit (Question n m) Nat (Matrix n m) where
  admissible a := a.history.debts |> fun r =>
    sumMembers n r = sumMembers m a.history.claims ∧ within r a.history.claims a.history.paid
  possible a := fits a.history.debts a.history.claims a.history.paid
  derives a _ q k := match q with
    | .debtor i => k = rows a.history i
    | .creditor j => k = cols a.history j
    | .pair i j => lower a.history i j = k ∧ upper a.history i j = k
  satisfies x q k := match q with
    | .debtor i => debits x i = k
    | .creditor j => receipts x j = k
    | .pair i j => x i j = k
  gap a q := match q with
    | .pair i j => lower a.history i j < upper a.history i j
    | _ => False

variable (a : Assessment (Data n m) Unit)
local notation "D" => a.history

theorem witness_iff (ok : model.admissible a) (x : Matrix n m) :
    Witness model a x ↔ fits (D).debts (D).claims (D).paid x := by
  refine ⟨fun h => h.1,fun v => ⟨v,?_⟩⟩
  obtain ⟨_,r,c⟩ := (remainder ..).mp v
  intro _ q k h
  cases q with
  | debtor i => exact (r i).trans h.symm
  | creditor j => exact (c j).trans h.symm
  | pair i j =>
    have e := (exposure _ _ _ ok.1 ok.2 i j (x i j)).mp ⟨x,v,rfl⟩
    change lower D i j = k ∧ upper D i j = k at h
    change x i j = k
    unfold lower upper rows cols at h
    unfold allowed at e
    omega

theorem joint : JointlyRealizable (model (n := n) (m := m)) := by
  intro a h
  obtain ⟨x,v⟩ := (posting_iff a.history.debts a.history.claims a.history.paid).mpr h
  exact ⟨x,(witness_iff a h x).mpr v⟩

theorem ambiguity (ok : model.admissible a) (i : Fin n) (j : Fin m) :
    model.gap a (.pair i j) ↔
      ∃ x y, Witness model a x ∧ Witness model a y ∧ x i j ≠ y i j := by
  have w (k : Nat) : (∃ x, Witness model a x ∧ x i j = k) ↔
      lower D i j ≤ k ∧ k ≤ upper D i j := by
    simp only [witness_iff a ok,exposure _ _ _ ok.1 ok.2,lower,upper,rows,cols,allowed]
    omega
  change lower D i j < upper D i j ↔ _
  constructor
  · intro h
    obtain ⟨x,v,b⟩ := (w _).mpr ⟨Nat.le_refl _,Nat.le_of_lt h⟩
    obtain ⟨y,u,c⟩ := (w _).mpr ⟨Nat.le_of_lt h,Nat.le_refl _⟩
    exact ⟨x,y,v,u,by omega⟩
  rintro ⟨x,y,v,u,ne⟩
  have l := (w _).mp ⟨x,v,rfl⟩
  have r := (w _).mp ⟨y,u,rfl⟩
  omega

end Obligations.Audit.BookMatrix
