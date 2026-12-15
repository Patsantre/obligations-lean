import Audit.BookSalesSplit
namespace Obligations.Audit.BookFill.Sales
open Consistency Composition BookReadings BookChronology Identity
open Surety
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

def applyLots (o : PostedPayments Id P) (b : Balances) : List Lot → PostedPayments Id P
  | [] => o
  | x :: xs =>
    let d := allocate b x.proceeds
    applyLots (receive o x.sold.day d) d.remaining xs

def ordered : List Lot → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.sold.day ≤ y.sold.day) ∧ ordered xs

def through (t : Nat) (xs : List Lot) := xs.filter fun x => decide (x.sold.day ≤ t)

variable (o : PostedPayments Id P) (b : Balances) (xs : List Lot)

theorem unchanged :
    let a := applyLots o b xs
    a.file.journal = o.file.journal ∧ a.file.loan.id = o.file.loan.id ∧
    a.file.terms = o.file.terms ∧ a.file.loan.debtor = o.file.loan.debtor ∧
    a.file.loan.creditor = o.file.loan.creditor := by
  induction xs generalizing o b with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons x _ ih => exact ih (receive o x.sold.day (allocate b x.proceeds)) _

theorem before_all (t : Nat) (early : ∀ x ∈ xs, t < x.sold.day) :
    accounts (applyLots o b xs) t = accounts o t := by
  induction xs generalizing o b with
  | nil => rfl
  | cons x xs ih =>
    rw [applyLots,ih _ _ (fun y h => early y (List.mem_cons_of_mem _ h)),accounts_move]
    simp [Nat.not_le_of_lt (early x (.head _))]

theorem dated (t : Nat) (ord : ordered xs) :
    let part := splitAll b (through t xs)
    accounts (applyLots o b xs) t =
      ⟨(accounts o t).originalCreditor - part.toCreditor,(accounts o t).surety - part.toSurety⟩ := by
  induction xs generalizing o b with
  | nil => simp [through,applyLots,splitAll]
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := ord
    by_cases h : x.sold.day ≤ t
    · simp only [through,List.filter_cons,decide_eq_true h,if_true,splitAll,applyLots,add]
      rw [ih _ _ tail,accounts_move]
      simp only [h,if_true,through,Nat.sub_sub]
    have prior : ∀ y ∈ x :: xs, t < y.sold.day := by
      rintro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · omega
      exact Nat.lt_of_lt_of_le (Nat.lt_of_not_ge h) (first y mem)
    have no : through t (x :: xs) = [] := by
      cases eq : through t (x :: xs) with
      | nil => rfl
      | cons y ys =>
        have mem : y ∈ through t (x :: xs) := eq.symm ▸ List.Mem.head _
        obtain ⟨hit,le⟩ := List.mem_filter.mp mem
        exact False.elim (Nat.not_le_of_lt (prior y hit) (of_decide_eq_true le))
    simp only [no,before_all o b _ t prior,splitAll,Nat.sub_zero]

theorem balances_at (t : Nat) (ord : ordered xs) (stable : accounts o t = b) :
    accounts (applyLots o b xs) t = (splitAll b (through t xs)).remaining := by
  have eq := dated o b xs t ord
  rw [stable] at eq
  rw [eq]
  obtain ⟨_,_,u,v⟩ := conserved b (through t xs) ⟨none,.prohibited⟩
  have one := Nat.sub_eq_of_eq_add (u.symm.trans (Nat.add_comm _ _))
  have two := Nat.sub_eq_of_eq_add (v.symm.trans (Nat.add_comm _ _))
  rw [one,two]

end Obligations.Audit.BookFill.Sales
