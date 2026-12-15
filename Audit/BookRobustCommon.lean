import Audit.BookCoheirIntegration
namespace Obligations.Audit.BookRobust
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookCoheir BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


variable (l : Ledger) (w : Window)

def high := min w.hi l.openBalance
def active := ∃ z, l.compatible w z
def accepts (z : Nat) (y : Amounts) := l.b.collects z (add (paid l.rows) y)
def common (y : Amounts) := active l w ∧ ∀ z, l.compatible w z → accepts l z y
def possible (y : Amounts) := ∃ z, l.compatible w z ∧ accepts l z y
def balance (z : Nat) := after l.b z (paid l.rows)

theorem shrink (z t : Nat) (le : z ≤ t) (y : Amounts) (h : accepts l t y) :
    accepts l z y := by
  obtain ⟨e,c,o,p⟩ := h
  refine ⟨by omega,c,o,?_⟩
  unfold Budget.residual at p ⊢
  omega

variable {f : BookCoheir.File} {currency : String} (check : f.scan currency = .ok l)


theorem endpoints : active l w ↔ w.lo ≤ high l w := by
  simp only [active,possible_at _ _ _ check,high]
  constructor
  · rintro ⟨_,a,b⟩; omega
  exact fun h => ⟨_,Nat.le_refl _,h⟩

theorem always (y : Amounts) : common l w y ↔
    l.compatible w (high l w) ∧ accepts l (high l w) y := by
  constructor
  · rintro ⟨h,use⟩
    have c := (possible_at _ _ _ check w (high l w)).mpr
      ⟨(endpoints l w check).mp h,Nat.le_refl _⟩
    exact ⟨c,use _ c⟩
  rintro ⟨c,h⟩
  exact ⟨⟨_,c⟩,fun z hz => shrink l z _ ((possible_at _ _ _ check w z).mp hz).2 y h⟩

theorem sometimes (y : Amounts) : possible l w y ↔
    l.compatible w w.lo ∧ accepts l w.lo y := by
  constructor
  · rintro ⟨z,c,h⟩
    obtain ⟨a,b⟩ := (possible_at _ _ _ check w z).mp c
    exact ⟨(possible_at _ _ _ check w _).mpr ⟨Nat.le_refl _,by omega⟩,shrink l _ z a y h⟩
  exact fun h => ⟨_,h⟩

theorem valid_at (z : Nat) (c : l.compatible w z) : (balance l z).valid :=
  after_valid _ _ _ (BookCoheir.File.valid _ _ ((BookCoheir.File.scan_exact ..).mp check).1) c.2

theorem total_at (z n : Nat) (c : l.compatible w z) :
    (∃ y, accepts l z y ∧ sum y l.b.others = n) ↔ n ≤ (balance l z).ceiling 0 := by
  rw [← realizable _ (valid_at l w check z c) 0 n (Nat.zero_le _)]
  simp only [balance,sequence _ _ _ c.2,accepts]
  rfl

end Obligations.Audit.BookRobust
