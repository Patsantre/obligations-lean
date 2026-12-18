import Audit.BookPriceCutsComplete
import Audit.BookCessionRiskTests
namespace Obligations.Audit.BookRiskCuts
open ClaimTransfer ClaimTransfer.Bargain BookAssetCuts BookPaperCuts BookDateCuts BookPriceCuts
open BookAssentCuts (Item)
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

def book (law early pass : Bool) : Book Nat Nat Item :=
  {contract := contract 7,facts := papers 5,rights := [origin],
   history := {register := evidence 2 6,payments := rows early pass},
   upstream := fun k => if k = 101 then some {upstream law with payments := []} else none,
   groundForm := some ⟨101,normal⟩}

def seller (law early pass : Bool) (promised : Nat) : Warranty.Case Nat Nat Item :=
  {book := book law early pass,deal := 92,version := 1,right := 101,
   timing := .future (tick 1),promisedUnits := some promised,inventoryThrough := last}

def report (law early pass : Bool) : Except Bargain.Problem (Nat × Nat × Nat × Nat × Nat) := do
  let x ← (book law early pass).rightAt 101 last last
  let u ← x.collected
  return (x.assigned,x.actuallyReceived,u.least,u.most,u.handed)

variable (law early pass : Bool)
def low (e p : Bool) : Nat := if e && !p then 1 else 0
def high (p : Bool) : Nat := if p then 0 else 1

theorem settlement :
    report law early pass = .ok (debt early pass,if pass then 1 else 0,
      low early pass,high pass,if pass then 1 else 0) := by
  cases law <;> cases early <;> cases pass <;> rfl

theorem reconcile (z : Nat) :
    BookRemit.Feasible .all [lot early pass] z ↔ low early pass ≤ z ∧ z ≤ high pass := by
  rw [rangeOf]
  cases early <;> cases pass <;> simp [low,high] <;> omega

def surety : Surety.Terms Nat Nat :=
  {id := 201,debtor := 1,creditor := 5,surety := 4,formation := .writtenAgreement,
   scope := .specified 101,effectiveFrom := 48,totalPaymentLimit := some 1}

def demand (l e p : Bool) (size : Nat) (t : Moment) :=
  (seller l e p size).suretyPrincipal (some surety) t last

def costs (a b r : Nat) : Warranty.Loss Nat Item :=
  ⟨.insufficient,.money 7,last,a,b,r⟩

def relief (a b r : Nat) (allocation : Warranty.Refund := .attributed 5) :
    Warranty.Remedies Nat Nat Item :=
  {deal := 92,version := 1,right := 101,seller := 4,buyer := 5,currency := .money 7,
   completeThrough := last,assessment := some ⟨.insufficient,tick 7,tick 7,allocation⟩,
   losses := [⟨101,301,⟨50,1⟩,costs a b r⟩]}

def quote (l e p : Bool) (size a b r : Nat) (allocation : Warranty.Refund := .attributed 5) :=
  ((seller l e p size).recovery (relief a b r allocation) last last).map fun x =>
    (x.returnDue,x.lossDue)

end Obligations.Audit.BookRiskCuts
