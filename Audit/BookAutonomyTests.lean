import Audit.BookAutonomyTable
namespace Obligations.Audit.BookAutonomy
open IndependentGuarantee IndependentGuarantee.Independence
variable {K P : Type} [DecidableEq K] [DecidableEq P]

def bank (scope : AssignedSetoff String) :=
  {BookPromise.promise with assignedSetoff := scope}

def line (scope : AssignedSetoff String) (id : String) (t : Nat) : Line (bank scope) :=
  ⟨{active := {id := id, originalCreditor := "наследник",debtor := "фонд",currency := "RUB",
               aroseOn := 0,readyFrom := 0,face := 25,assignment := some ⟨"банк",0⟩},
    declaration := ⟨"заявление","г","вызов",id,"банк","фонд",25,t,.received t⟩,
    passiveReadyFrom := 0},rfl,rfl⟩

theorem crossing :
    check [line .prohibited "а" 12] [line .prohibited "а" 11] = true ∧
    check [line .prohibited "б" 17] [line .prohibited "б" 16] = true ∧
    check [line .prohibited "а" 12,line .prohibited "б" 17]
      [line .prohibited "а" 11,line .prohibited "б" 16] = false := by decide

theorem direct_permission :
    check [line (.specified ["а"]) "а" 12,line (.specified ["а"]) "б" 17]
      [line (.specified ["а"]) "б" 16] = true ∧
    check [] [line (.specified ["а"]) "а" 11] = false ∧
    check [] [line .prohibited "а" 11] = true := by decide

theorem wrong_party :
    let l := line .prohibited "а" 15
    ¬passes (some ⟨"г","банк","другой",14,.anyFromPrincipal⟩) l := by
  intro l
  rw [passes_iff]
  simp [aligned,bank,BookPromise.promise,BookBank.terms,BookCashBankTests.L]
  decide

end Obligations.Audit.BookAutonomy
