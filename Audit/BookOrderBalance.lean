import Audit.BookOrderAutomatic
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def later (xs : List Lot) (t : Moment) (ref : Nat) (r : Relation) :=
  xs.filter fun x => r (assignment t ref,cash x)

theorem partition (xs : List Lot) (t : Moment) (ref : Nat) (r : Relation)
    (ok : chronological r) :
    atTransfer xs t ref r + total (later xs t ref r) = total xs := by
  unfold atTransfer later
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases ok.1.total _ _ (separate t ref x) with h|h <;>
      simp only [List.filter_cons,h,reverse ok.1 _ _ h,if_true,Bool.false_eq_true,
        if_false,total] <;> omega

variable {a : Archive P} {rows : List (Notice String)}
variable (ds : I → Draft a rows) (policy : Policy P)
    (vs : I → Input P) (edge : I → I → Bool)

def balanced (r : Relation) (i : I) :=
  let v := ds i
  let rest := later v.data.lots v.deal.effective (reference (vs i)) r
  v.gross + total rest = total v.data.lots ∧
  ∀ b : Balances, add (allocate b v.gross)
    (splitAll (allocate b v.gross).remaining rest) = splitAll b v.data.lots

theorem balance105 (h : filed ds policy vs) (ids : List I) (cover : ∀ i, i ∈ ids)
    (passed : audit a.journal rows vs edge ids = some true) :
    ∃ (r : Relation) (ok : explains ds (keyOf vs (reference ∘ vs)) r),
      chronological r ∧
      JointlyRealizable (Fixed.shared (chosen ds (keyOf vs (reference ∘ vs)) r ok)
        policy (fun i l => edge i l = true)) ∧ ∀ i, balanced ds vs r i := by
  obtain ⟨r,ok,c,j⟩ := (automatic105 ds policy vs edge h ids cover).mp passed
  refine ⟨r,ok,c,j,?_⟩
  intro i
  have hit := ok i
  unfold observations observe keyOf at hit
  rw [(h i).2.2.2.2.2.1] at hit
  have eq := (exact_amount _ _ _ _ _ c).mp hit
  have sum := partition (ds i).data.lots (ds i).deal.effective (reference (vs i)) r c
  simp only [Function.comp_apply] at eq
  rw [eq] at sum
  refine ⟨sum,?_⟩
  intro b
  rw [split_exact,successive,sum,split_exact]
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
