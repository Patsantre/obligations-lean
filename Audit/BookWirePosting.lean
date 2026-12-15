import Audit.BookWires

namespace Obligations.Audit.BookWires
open Consistency Composition PaymentAllocation PaymentComponents DesignatedPayment WireConsistency
open BookPayments BookReadings WireBook
open Surety (Moment)
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B]
  (w : Book s B L)
variable (c : BookPayments.Contract) (h : Horizon)

theorem shares (a : Debts) (x : Row)
    (p : Payment (input c h (principal a) (transfer w a x)))
    (e : post (input c h (principal a) (transfer w a x)) = .ok p) (i : Side) :
    component p.shares i = if x.side = i then paymentPart w a x else 0 := by
  let n := paymentPart w a x
  have cap : n ≤ (a x.side).principal := Nat.sub_le ..
  change (Order.only x.side).credit (principal a) n = .ok p at e
  change _ = if x.side = i then n else 0
  generalize x.side = k at cap e ⊢
  have room : ¬ (principal a).total < n := by
    cases k <;> simp only [principal,Amounts.total] <;> omega
  cases k <;>
    simp [Order.credit,Order.allocate,Nat.min_eq_left cap,principal,cap,Amounts.total,
      show ¬ (a .first).principal + (a .second).principal < n from room,
      pure,Except.pure,bind,Except.bind] at e <;>
    cases e <;> cases i <;> rfl

theorem next (a : Debts) (x : Row)
    (p : Payment (input c h (principal a) (transfer w a x)))
    (e : post (input c h (principal a) (transfer w a x)) = .ok p) :
    remaining ⟨_,p,e⟩ = principal (update w a x) := by
  apply (Amounts.mk.injEq ..).mpr
  constructor <;> first
    | change (a .first).principal - component p.shares .first = _
      rw [shares w c h a x p e]
      have := part w a x .first
      omega
    | change (a .second).principal - component p.shares .second = _
      rw [shares w c h a x p e]
      have := part w a x .second
      omega

theorem in_cut (cut : Nat) (xs : List (Entry K B L)) :
    ∀ x ∈ collect w cut xs, x.day ≤ cut := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    rw [collect]
    dsimp only
    split
    · split
      · exact List.forall_mem_cons.mpr ⟨by assumption,ih⟩
      · exact ih
    · exact ih

end Obligations.Audit.BookWires
