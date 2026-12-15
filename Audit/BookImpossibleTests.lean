import Audit.BookForgiveTests
import Obligations.Impossibility
namespace Obligations.Audit.BookImpossible
open Impossibility BookStaff BookForgive

def debt : Discharge.Duty String Nat :=
  ⟨{schedule := ⟨⟨"a","a","e",10,20,time⟩,time,1,[],[],time⟩},true⟩

def admit (p q permanent : Option Bool) :=
  match atFormation ⟨evidence p,evidence q,evidence permanent⟩ debt time with
  | .ok v => some v.isSome
  | .error _ => none

theorem alternatives (p q z : Option Bool) :
    admit p q z =
      if some true ∈ [p,q] ∨ z = some false then some true
      else if p = some false ∧ q = some false ∧ z = some true then some false else none := by
  cases p <;> cases q <;> cases z <;> repeat' first | rfl | cases ‹Bool›
end Obligations.Audit.BookImpossible
