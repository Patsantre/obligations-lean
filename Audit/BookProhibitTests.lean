import Audit.BookOffsetTests
import Obligations.Setoff
namespace Obligations.Audit.BookProhibit
open Setoff BookOverdue BookStaff

def notice (due : Nat) (law pact : Option Bool) : Notice Nat :=
  {id := "n",active := {target := ⟨"a","a",20,10⟩,subject := .money "R",term := .dated [⟨day due,1⟩]},
   passive := {target := ⟨"b","b",10,20⟩,subject := .money "R",term := .onDemand none},
   declarant := 10,recipient := 20,delivery := .received 20,
   prohibitions := [.statute "s" (evidence law),.contract "p" (evidence pact)]}

def clear (law pact : Option Bool) := (notice 10 law pact).permitted (day 20)

theorem veto (law pact : Option Bool) :
    clear law pact = if law = some true ∨ pact = some true then some false
      else if law = none ∨ pact = none then none else some true := by
  cases law <;> cases pact <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookProhibit
