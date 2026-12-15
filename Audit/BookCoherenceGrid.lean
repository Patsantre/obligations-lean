import Lean.Elab.Command
import Audit.BookCoherenceExistence
open Obligations.Audit Obligations.Audit.BookFill Obligations.Audit.BookSanctionTests

namespace Obligations.Audit.BookFill.CoherenceGrid

def choices : List (Option Nat) := none :: (List.range 42).map some
def gaps : List (Option Int) := none :: (List.range 33).map (fun n : Nat => some (Int.ofNat n - 1))
def sweep (t : BookSanctions.Terms String String) (expected : Option Nat → Bool) :=
  let tests := choices.bind fun x => gaps.map fun g =>
    let ok := Origin.check105 (ctx t) BookBankGap.actual x g
    let oracle := expected x && (match g with | none => true | some v => decide (0 ≤ v ∧ v ≤ 30))
    (ok,ok != oracle)
  (tests.length,(tests.filter Prod.fst).length,(tests.filter Prod.snd).length)

run_cmd do
  let openCase := sweep pending (fun x => x.any (fun n => decide (12 ≤ n ∧ n ≤ 39)))
  let filed := sweep policy (fun x => x == some 16)
  let missing := sweep tiny (fun x => x.isNone)
  unless openCase == (1462,896,0) && filed == (1462,32,0) && missing == (1462,32,0) do
    throwError "Расхождение при проверке судебной суммы и банковской разницы"

end Obligations.Audit.BookFill.CoherenceGrid
