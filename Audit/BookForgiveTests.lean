import Audit.BookRenewTests
import Obligations.Forgiveness
namespace Obligations.Audit.BookForgive
open Forgiveness BookStaff

def relax (rights intent gift : Option Bool) :=
  let y := evidence (some true)
  let a : Release Nat := {
    id := "r",main := ⟨"a","a",10,20⟩,formation := .signed time y,
    creditorAssented := y,otherwiseValid := y,thirdPartyRightsIntact := evidence rights,
    donativeIntent := evidence intent,giftPermitted := evidence gift}
  a.permitted time

theorem independent (gift : Option Bool) (rights : Option Bool) :
    relax rights (some false) gift = rights := by
  cases rights <;> cases gift <;> repeat' first | rfl | cases ‹Bool›

theorem uncertain (i g : Option Bool) :
    relax none i g = if i = some true ∧ g = some false then some false else none := by
  cases i <;> cases g <;> repeat' first | rfl | cases ‹Bool›

def trit (n : Nat) : Option Bool := if n = 0 then none else some (n = 2)
def code (o : Option Bool) : Nat := (o.map (fun v => if v then 2 else 1)).getD 0
end Obligations.Audit.BookForgive
