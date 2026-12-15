import Audit.BookBeneficiaryCurve
namespace Obligations.Audit.BookBeneficiary
open IndependentGuarantee IndependentGuarantee.BeneficiaryLiability IndependentGuarantee.Variation
open BookCashBankTests (L fixedAmount)
open Surety (Moment)
variable {K P : Type}

def upper : List Point → Nat → Nat → Nat
  | [],_,cap => cap
  | a::xs,n,cap => min (a.attributable + (n - a.reimbursed)) (upper xs n cap)

theorem upper_ge (xs : List Point) (n b cap : Nat) :
    b ≤ upper xs n cap ↔ b ≤ cap ∧ ∀ a ∈ xs, b ≤ a.attributable + (n - a.reimbursed) := by
  induction xs with
  | nil => simp [upper]
  | cons a xs ih => simp [upper,Nat.le_min,ih,and_left_comm]

theorem insert (xs : List Point) (n b : Nat) :
    compatible (⟨n,b⟩ :: xs) ↔
      compatible xs ∧ lower xs n ≤ b ∧ (∀ a ∈ xs, b ≤ a.attributable + (n-a.reimbursed)) := by
  rw [lower_le]
  constructor
  · intro h
    exact ⟨fun x hx y hy => h x (by simp [hx]) y (by simp [hy]),
      fun x hx => h x (by simp [hx]) _ (List.mem_cons.mpr (.inl rfl)),
      fun x hx => h _ (List.mem_cons.mpr (.inl rfl)) x (by simp [hx])⟩
  rintro ⟨h,l,u⟩ x hx y hy
  rcases List.mem_cons.mp hx with e|m <;> rcases List.mem_cons.mp hy with f|k
  · subst x y; simp [fits]
  · subst x; exact u y k
  · subst y; exact l x m
  exact h x m y k

def anchors (paid loss : Nat) (xs : List Point) := ⟨0,0⟩ :: ⟨paid,loss⟩ :: xs

theorem interval (paid loss : Nat) (xs : List Point) (n b : Nat) (time : n ≤ paid) :
    (∃ f, allowed f ∧ extendsRows f (anchors paid loss xs) ∧ f n = b) ↔
      compatible (anchors paid loss xs) ∧
        lower (anchors paid loss xs) n ≤ b ∧ b ≤ upper (anchors paid loss xs) n loss := by
  have point : (∃ f, allowed f ∧ extendsRows f (anchors paid loss xs) ∧ f n = b) ↔
      ∃ f, allowed f ∧ extendsRows f (⟨n,b⟩ :: anchors paid loss xs) := by
    simp [extendsRows,and_left_comm,and_assoc,and_comm]
  rw [point,curve_iff,insert,upper_ge]
  constructor
  · rintro ⟨h,l,u⟩
    exact ⟨h,l,by simpa [Nat.sub_eq_zero_of_le time] using u ⟨paid,loss⟩ (by simp [anchors]),u⟩
  exact fun ⟨h,l,_,u⟩ => ⟨h,l,u⟩

end Obligations.Audit.BookBeneficiary
