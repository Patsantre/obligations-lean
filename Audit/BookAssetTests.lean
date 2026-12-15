import Audit.BookAssetFilter
namespace Obligations.Audit.BookAsset
open SecurityPayment
variable {K P : Type}

variable [DecidableEq K] [DecidableEq P]
def run (t : Terms K P) (s : State K P) : List (K × Nat) → State K P
  | [] => s
  | (id,m)::xs => run t (s.applyCredit t id m) xs

inductive Insert (t : Terms K P) :
    State K P → List (K × Nat) → List (K × Nat) → Prop where
  | nil (s) : Insert t s [] []
  | keep {s : State K P} {i m xs ys} :
      Insert t (s.applyCredit t i m) xs ys → Insert t s ((i,m)::xs) ((i,m)::ys)
  | skip {s : State K P} {i m xs ys} {a : DebtAccount K P} :
      s.debts.lookup i = some a → a.debt.asset ≠ t.asset →
      Insert t s xs ys → Insert t s xs ((i,m)::ys)

theorem invariant {t : Terms K P} {s : State K P} {xs ys} (h : Insert t s xs ys) :
    run t s xs = run t s ys := by
  induction h with
  | nil => rfl
  | keep _ ih => exact ih
  | skip found diff _ ih =>
    rw [run, otherAssetIsPreserved _ _ _ _ _ found diff]
    exact ih

open BookReserve
set_option maxRecDepth 8192
theorem shares : report (file (.shares 1) (.shares 1) .delivery 0) 4 =
    .inr (0,2,8,some 0) := by decide
theorem otherIssue : report (file (.shares 1) (.shares 2) .delivery 0) 4 =
    .inr (0,10,0,some 8) := by decide
theorem item : report (file (.individual 1) (.individual 1) .delivery 0) 4 =
    .inl .asset := by decide

end Obligations.Audit.BookAsset
