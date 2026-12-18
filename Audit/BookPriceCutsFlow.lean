import Audit.BookPriceCutsFile
namespace Obligations.Audit.BookPriceCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

open BookAssentCuts (Item)
abbrev Row := ClaimTransfer.Entry Nat (Posting Nat Nat Item)

def received (early : Bool) : Row :=
  ⟨101,900,tick (if early then 7 else 8),.pay ⟨1,4,.money 7,1,false⟩⟩
def sent : Row := ⟨101,901,⟨50,3⟩,.forward 900 ⟨4,5,.money 7,1,false⟩⟩
def rows (early pass : Bool) := received early :: (if pass then [sent] else [])
def prior (law early pass : Bool) := {upstream law with payments := rows early pass}
def chainOf (law early pass : Bool) : Series Nat Nat Item :=
  {(resolved law last none).2 with base := prior law early pass}

variable (law early pass : Bool)
theorem formation :
    compose normal (resale 3) origin (prior law early pass) (evidence 2 6) last last =
      .ok (.identified .futureAcquisition (tick 3),chainOf law early pass) := by
  cases law <;> cases early <;> cases pass <;> rfl

def statement (c : Series Nat Nat Item) := do
  let s ← c.atTime last
  return (s.account.holder,s.account.holderBalance,s.collected 4 5,s.account.atOld.lookup 900)

def lot (beforeNotice forwarded : Bool) : AtOld :=
  if beforeNotice then
    if forwarded then {handedFromCredited := 1} else {credited := 1}
  else if forwarded then {handedFromMisdirected := 1,possibleAssigned := 1}
       else {misdirected := 1,possibleAssigned := 1}

def debt (e p : Bool) : Nat := if e || p then 0 else 1

theorem ledger :
    statement (chainOf law early pass) =
      .ok (5,debt early pass,(lot early pass).credited,some (lot early pass)) := by
  cases law <;> cases early <;> cases pass <;> rfl

theorem twice :
    statement {(chainOf law early true) with base :=
      {prior law early true with payments := rows early true ++ [sent]}} =
        statement (chainOf law early true) ∧
    statement {(chainOf law early true) with base :=
      {prior law early true with payments := rows early true ++ [{sent with id := 903,time := ⟨50,4⟩}]}} =
        .error .unsupportedRemittance := by
  cases law <;> cases early <;> exact ⟨rfl,rfl⟩

end Obligations.Audit.BookPriceCuts
