import Obligations.AssignedSetoff
namespace Obligations.Audit.BookSetoffNotice
open AssignedSetoff
open Surety (Moment)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
def day (d : Nat) : Moment := ⟨d,0⟩

def price (t : Moment) (share : Nat) (known : Bool) : Case Nat :=
  let deal : ClaimTransfer.Proposal String Nat :=
    {id := "sale", move := ⟨"price",10,20,30,day 6⟩, route := .agreement true true}
  let letter : ClaimTransfer.Notice String Nat := {
    deal := deal.id, right := deal.move.right, sender := 20, addressedTo := 10,
    namedCreditor := 30, identifiesScope := true, form := .signedPaper,
    sent := day 7, delivery := if known then .received t else .unproved}
  {contract := "contract", dueDay := 4, chain := {base := {
    claim := ⟨"price",10,20,.money "R",100,true,.ordinary⟩,
    opening := day 1, completeThrough := day 30, proposal := deal,
    scope := {principal := .amount share}, notices := [letter]}}}

def counter (opened : Moment) : Discharge.Duty String Nat :=
  ⟨{schedule := ⟨⟨"advance","a","e",20,10,day 13⟩,opened,60,[],[],day 30⟩},true⟩

def sample (t basis opened : Moment) (share cap : Nat) (known : Bool)
    (mode : Option Reading := none) :=
  let c := price t share known
  let d := counter opened
  let b : Basis Nat := ⟨"source",d.target,basis,true⟩
  let n : Setoff.Notice Nat := {
    id := "offset",active := {target := d.target,subject := .money "R",term := .onDemand none},
    passive := c.price, declarant := 10,recipient := 30,delivery := .received 20,limit := some cap}
  let book : Discharge.Book String Nat := {duties := [d]}
  let v := match mode with
    | none => assess c book b n
    | some r => assess c book b n r
  v.map (Option.map fun r => (r.retained,r.holderRemaining,r.applied))

theorem same_instant :
    sample (day 10) (day 10) (day 10) 75 55 true = .ok (some (25,75,0)) ∧
    sample (day 10) (day 10) (day 10) 75 55 true (some .inclusive322) = .ok (some (25,20,55)) ∧
    sample ⟨10,1⟩ (day 10) (day 10) 75 55 true = .ok (some (25,20,55)) := by
  exact ⟨rfl,rfl,rfl⟩

theorem missing :
    sample (day 10) (day 10) (day 10) 75 55 false = .error (.notice .delivery) := by rfl
end Obligations.Audit.BookSetoffNotice
