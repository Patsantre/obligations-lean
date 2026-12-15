import Audit.BookCoheirEvidence
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


def add (x y : Amounts) : Amounts := fun i => x i + y i

theorem sum_add (ks : List String) (x y : Amounts) :
    sum (add x y) ks = sum x ks + sum y ks := by
  induction ks with
  | nil => rfl
  | cons i ks ih => rw [sum,sum,sum,ih]; unfold add; omega

variable (b : Budget) (z : Nat) (x : Amounts)

def after : Budget :=
  {b with debt := b.residual z - sum x b.others, spent := add b.spent x}

theorem after_valid (h : b.valid) (ok : b.collects z x) : (after b z x).valid := by
  refine ⟨h.1,h.2.1,?_⟩
  intro i m
  have c := h.2.2 i m
  change b.spent i + x i ≤ b.value i
  cases m with
  | head => simp only [after] at c ⊢; rw [(limits _ h _ _ ok).1]; omega
  | tail _ t =>
    have le := ok.2.1 _ t
    unfold Budget.room at le
    omega

theorem sequence (ok : b.collects z x) (y : Amounts) :
    (after b z x).collects 0 y ↔ b.collects z (add x y) := by
  have first := ok.2.2.2
  constructor
  · rintro ⟨_,le,none,cap⟩
    refine ⟨ok.1,?_,fun i m => by rw [add,ok.2.2.1 i m,none i m,Nat.zero_add],?_⟩
    · intro i m
      have a := ok.2.1 i m
      have k := le i m
      simp only [after,add,Budget.room] at a k ⊢
      omega
    rw [sum_add]
    change sum y b.others ≤ b.residual z - sum x b.others - 0 at cap
    omega
  rintro ⟨_,le,none,cap⟩
  refine ⟨Nat.zero_le _,?_,?_,?_⟩
  · intro i m
    have a := le i m
    simp only [after,add,Budget.room] at a ⊢
    omega
  · intro i m
    have z0 := none i m
    unfold add at z0
    omega
  rw [sum_add] at cap
  change sum y b.others ≤ b.residual z - sum x b.others - 0
  omega

theorem remaining (h : b.valid) (ok : b.collects z x) :
    sum x b.others + (after b z x).ceiling 0 = b.ceiling z := by
  have e := delta b.others x b.room ok.2.1
  have sameRoom : (after b z x).capacity = sum (fun i => b.room i - x i) b.others := by
    apply same
    intro i _
    simp only [after,add,Budget.room]
    omega
  have le := (limits _ h _ _ ok).2.1
  unfold Budget.ceiling at le ⊢
  rw [sameRoom]
  change sum x b.others + min (b.residual z - sum x b.others - 0) _ = _
  unfold Budget.capacity at *
  omega

theorem payment_window (w : Window) :
    (∃ t, allowed b w t ∧ b.collects t x) ↔ allowed b w w.lo ∧ b.collects w.lo x := by
  constructor
  · rintro ⟨t,⟨lo,hi,d⟩,_,each,off,cap⟩
    unfold Budget.residual at cap
    exact ⟨⟨Nat.le_refl _,by omega,by omega⟩,by omega,each,off,by unfold Budget.residual; omega⟩
  exact fun e => ⟨_,e⟩

end Obligations.Audit.BookCoheir
