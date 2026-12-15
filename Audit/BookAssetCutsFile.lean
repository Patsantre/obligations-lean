import Audit.BookEarnestCutsComplete
import Audit.BookAssetTests
import Audit.BookPersonalTests
namespace Obligations.Audit.BookAssetCuts
open ClaimTransfer SecurityPayment
open Surety (Moment)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

abbrev Source := SecurityPayment.File Nat Nat
abbrev Dossier := ClaimTransfer.File Nat Nat (Asset Nat)
def stamp : Surety.Moment := ⟨49,0⟩
def last : Surety.Moment := ⟨51,0⟩
def change (right who old : Nat) : Proposal Nat Nat :=
  {id := 91,move := ⟨right,who,old,4,⟨49,1⟩⟩,route := .agreement true true}
def buy := change 101 1 2
def shares := change 4 2 3
def cash (first : Bool) := BookEarnestCuts.posted first 30 6
def stock (n : Nat) := BookReserve.file (.shares 1) (.shares n) .delivery 0

def openAt (src : Source) (t : Surety.Moment) (p : Proposal Nat Nat) (ch : Character := .ordinary) :=
  ClaimTransfer.File.fromSecurity src t last p ch

def title (src : Source) (t : Surety.Moment) (p : Proposal Nat Nat) (ch : Character := .ordinary) := do
  let f ← (openAt src t p ch).toOption
  let s ← (f.atTime last).toOption
  return (s.finding,s.holder,s.remaining,f.claim.monetary)

theorem oldCut :
    title (cash true) ⟨46,3⟩ buy = some (.passed,4,30,true) ∧
    title (cash true) stamp buy = some (.passed,4,1,true) ∧
    title (cash false) ⟨46,3⟩ buy = some (.passed,4,30,true) ∧
    title (cash false) stamp buy = some (.noExistingBalance,2,0,true) ∧
    title (stock 1) ⟨2,1⟩ shares = some (.passed,4,8,false) ∧
    title (stock 1) stamp shares = some (.noExistingBalance,3,0,false) ∧
    title (stock 2) stamp shares = some (.passed,4,8,false) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def expenses (person later special : Bool) (who : Nat) : Costs Nat Nat :=
  {currency := 7,debtorIsIndividual := person,applyPlenum18 := later,specialSecuritiesRule := special,
   fromOldAtOpening := 10,fromNewAtOpening := 5,
   entries := [⟨91,1,⟨50,1⟩,.incurred who 7 80 20 true true⟩,
     ⟨91,2,⟨50,2⟩,.incurred who 7 10 40 true true⟩]}

def costs (f : Dossier) (person later special : Bool) :=
  ((expenses person later special f.claim.debtor).atTime f last).map fun b =>
    (b.basis,b.necessaryIncrease,b.solidary.remaining,b.excess)

def exampleFile (first : Bool) (ch : Character) : Dossier :=
  (openAt (cash first) stamp buy ch).toOption.get (by cases first <;> cases ch <;> decide)

end Obligations.Audit.BookAssetCuts
