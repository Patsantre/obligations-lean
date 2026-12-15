import Audit.BookDatedRebuild
namespace Obligations.Audit.BookEarlySale
open Surety BookFill BookFill.ChargeTests
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def sample (n : Nat) : Distribution := ⟨0,1000-n,0,⟨0,n⟩⟩

def positionOf (d : Distribution) :=
  (reviewed limited d provedIV 5 endDate enteredIV examined).toOption.join

def amountOf (n : Nat) := min 600 n - 250
def testPosition (n : Nat) : Bool :=
  match positionOf (sample n) with
  | none => n == 0
  | some r => decide (0 < n ∧ r.right = continued.id ∧ r.debtor = continued.debtor ∧
      r.holder = some continued.holder ∧ r.assigned = amountOf n ∧
      r.assigned + r.discharged = min 600 n)

def testDoc (n : Nat) : Bool :=
  let d := sample n
  let doc := document limited d provedIV endDate enteredIV
  match doc.toOption with
  | none => false
  | some f =>
    match f.onTransfer.toOption with
    | none => false
    | some a => decide (a.finding.passes = true ∧ a.holder = provedIV.buyer ∧
        a.holderBalance = min 600 n ∧ a.retained = n - min 600 n ∧
        a.otherUnapplied = 0 ∧ a.discharged = 0) &&
      ((titleFile limited d provedIV endDate enteredIV).atTime enteredIV.received).toOption.isSome

def base (n : Nat) : DebtPath String :=
  {initialPath with amount := n, running := {account := PluralObligation.Account.start _}}

def transitionOf (n : Nat) :=
  ((pathFile (base n)).atTime transferPlan.cut transferPlan.known).toOption

def routeOf (n : Nat) : Option (DebtPath String) := do
  let state ← transitionOf n
  return {base n with running := state.1, decision := state.2}

def testRoute (n : Nat) : Bool :=
  match transitionOf n with
  | none => false
  | some (b,d) => decide (d.mode = .replacement ∧ d.effective = some continued.effective ∧
      b.account.remaining = n - 250) &&
    amountsAfter {base n with running := b, decision := d} ==
      some (n-270,some (min 50 (n-270)))

end Obligations.Audit.BookEarlySale
