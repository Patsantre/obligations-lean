import Audit.BookMortalTests
import Obligations.Liquidation
namespace Obligations.Audit.BookWindup
open Liquidation BookStaff BookImpossible

def readEntry (k : RegistryKind) (established ordinary : Option Bool) :=
  let r : Registry Nat := ⟨10,"q",time,k,evidence established,evidence ordinary⟩
  r.ended time time

theorem preliminary (x y : Option Bool) :
    readEntry .windingUp x y = .ok false ∧ readEntry .reorganization x y = .ok false :=
  ⟨rfl,rfl⟩

theorem distinction (x y : Option Bool) :
    readEntry .inactiveExclusion x y =
      if x = none then .error (.evidence "q")
      else if x = some false then .ok false
      else if y = none then .error (.evidence "q")
      else if y = some false then .error .specialRule else .ok true := by
  cases x <;> cases y <;> repeat' first | rfl | cases ‹Bool›

theorem shared (v : Option Bool) :
    readEntry .liquidation v none = readEntry .inactiveExclusion v (some true) := by
  cases v <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookWindup
