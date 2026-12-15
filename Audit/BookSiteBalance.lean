import Audit.BookSiteBounds
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

theorem left_total (d : Debt) (p : Priority) (n : Nat) :
    (d.settle n p).remaining.total = d.total - n := by
  have eq := settlementConserves d n p
  have excess := (lastInLine d n p).2
  omega

private theorem empty (a b : Debt) (x : a.total = 0) (y : b.total = 0) : a = b := by
  cases a
  cases b
  simp only [Debt.total] at *
  simp only [Debt.mk.injEq]
  omega

theorem same_debt (d : Debt) (p : Priority) (x y : Nat) (le : x ≤ y) :
    (d.settle x p).remaining = (d.settle y p).remaining ↔ x = y ∨ d.total ≤ x := by
  constructor
  · intro eq
    have same := congrArg Debt.total eq
    rw [left_total,left_total] at same
    omega
  rintro (rfl|h)
  · rfl
  exact empty _ _ (by rw [left_total]; omega) (by rw [left_total]; omega)

variable (b : Book s B L) (day : Nat) (i : Side)
local notation "D" => Accounts.debt (Book.opening b) i

def after (choose : Entry K B L → Bool) :=
  ((D).settle (sum b day i choose b.rows) (b.opening.charges i).priority).remaining

theorem stable :
    (∀ choose, after b day i choose = closing b day i) ↔
      (¬ ∃ x ∈ b.rows, uncertain b i x) ∨ (D).total ≤ lower b day i := by
  rw [← spread b day i b.rows]
  unfold lower closing after
  constructor
  · intro h
    have le := (bounds b day i b.rows (fun _ => true)).1
    have eq := (same_debt _ _ _ _ le).mp (h (fun _ => true)).symm
    omega
  intro h choose
  obtain ⟨le,hi⟩ := bounds b day i b.rows choose
  exact ((same_debt _ _ _ _ le).mpr (by omega)).symm

def safeBalance : Option Debt :=
  if lower b day i = upper b day i ∨ (D).total ≤ lower b day i then some (closing b day i)
  else none

theorem safe_iff (d : Debt) :
    safeBalance b day i = some d ↔ ∀ choose, after b day i choose = d := by
  have le : lower b day i ≤ upper b day i := (bounds b day i b.rows (fun _ => true)).1
  have iff : (lower b day i = upper b day i ∨ (D).total ≤ lower b day i) ↔
      ∀ choose, after b day i choose = closing b day i := by
    rw [stable,← spread b day i b.rows]
    unfold lower upper at *
    omega
  constructor
  · unfold safeBalance
    split
    · rename_i h
      intro eq
      exact fun q => (iff.mp h q).trans (Option.some.inj eq)
    exact False.elim
  intro all
  have eq := all (fun _ => false)
  unfold after at eq
  rw [base] at eq
  change closing b day i = d at eq
  subst d
  exact if_pos (iff.mpr all)

theorem ledger_agrees [DecidableEq K] (book : Nat → Accounts s) (ok : Ledger b book) :
    safeBalance b day i = some ((book day).debt i) := by
  rw [safe_iff,exact_balance _ _ _ ok,stable]
  left
  rintro ⟨x,m,_,same,r,_⟩
  have known := (ledger_iff b).mp ⟨book,ok⟩ x m
  simp [legalDay,same,r] at known

end Obligations.Audit.BookSite
