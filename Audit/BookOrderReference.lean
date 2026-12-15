import Audit.BookOrderChronology
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def digits : List Char → Nat
  | [] => 0
  | c::cs => digits cs * UInt32.size + c.toNat + 1

theorem digits_lt (c d : Char) (x y : Nat) (lt : x < y) :
    x * UInt32.size + c.toNat + 1 < y * UInt32.size + d.toNat + 1 := by
  have b : c.toNat < UInt32.size := c.val.val.isLt
  have h := Nat.mul_le_mul_right UInt32.size (Nat.succ_le_of_lt lt)
  rw [Nat.succ_mul] at h
  omega

theorem digits_inj (xs ys : List Char) (eq : digits xs = digits ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons c cs ih =>
    cases ys with
    | nil => contradiction
    | cons d ds =>
      rw [digits,digits] at eq
      have a : digits cs = digits ds := by
        apply Nat.le_antisymm
        · exact Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt (digits_lt d c _ _ lt)) eq.symm)
        exact Nat.le_of_not_gt (fun lt => (Nat.ne_of_lt (digits_lt c d _ _ lt)) eq)
      rw [ih ds a] at eq ⊢
      have h : c.toNat = d.toNat := by omega
      obtain ⟨⟨⟨n,_⟩⟩,_⟩ := c
      obtain ⟨⟨⟨m,_⟩⟩,_⟩ := d
      change n = m at h
      subst m
      rfl

def pack (a b : Nat) := (a+b)*(a+b)+a

theorem pack_lt (a b c d : Nat) (h : a+b < c+d) : pack a b < pack c d := by
  have m := Nat.mul_le_mul (Nat.succ_le_of_lt h) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul,Nat.mul_succ] at m
  unfold pack
  omega

theorem pack_inj (a b c d : Nat) : pack a b = pack c d ↔ a = c ∧ b = d := by
  constructor
  · intro eq
    have same := Nat.le_antisymm
      (Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (pack_lt c d a b h)) eq.symm))
      (Nat.le_of_not_gt (fun h => (Nat.ne_of_lt (pack_lt a b c d h)) eq))
    unfold pack at eq
    rw [same] at eq
    omega
  rintro ⟨rfl,rfl⟩
  rfl

def number (s : String) := digits s.data
theorem number_inj (s t : String) : number s = number t ↔ s = t := by
  cases s; cases t
  exact ⟨fun h => congrArg String.mk (digits_inj _ _ h),fun h => congrArg number h⟩

def reference (v : Input P) :=
  pack (pack (number v.debt.1) (number v.debt.2)) (number v.deal.deal)

theorem identity (v w : Input P) :
    reference v = reference w ↔ v.debt = w.debt ∧ v.deal.deal = w.deal.deal := by
  simp only [reference,pack_inj,number_inj]
  exact and_congr ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩ Iff.rfl
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
