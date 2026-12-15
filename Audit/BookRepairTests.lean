import Audit.BookRepairRoute
namespace Obligations.Audit.BookRepair
open Damages
open BookRestored (ref date)
open Surety (Moment)

theorem combined (n r : Nat) : run 100 80 n r true = .ok (aggregate 100 80 n r) := by
  change Except.ok ((0+(100+n)-(0+min (100+n) (0+r))+0) -
    (0+min 20 (100+n-min (100+n) (0+r))+0)) = (Except.ok _ : Except (Issue String) Nat)
  congr 1
  simp only [aggregate,Loss.net]
  omega

theorem consistent (n r : Nat) :
    run 100 80 n r true = run 100 80 n r false ↔ r ≤ 80 ∨ n = 0 := by
  rw [actual,combined,pooled _ _ _ _ (by decide),targeted _ _ _ _ (by decide),Except.ok.injEq]
  omega

theorem casesOfReturn :
    resolve 100 80 50 100 none = none ∧
    resolve 100 80 50 100 (some true) = some 50 ∧
    resolve 100 80 50 100 (some false) = some 30 ∧
    resolve 100 80 50 80 none = some 50 := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookRepair
