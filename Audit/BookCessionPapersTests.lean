import Audit.BookCessionPapersAdvice
namespace Obligations.Audit.BookCessionPapers
open ClaimTransfer
open Surety (Moment)
open IndependentGuarantee.Presentation (CopyForm)
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open BookLetters

def file (mode : Nat) : Inventory String String :=
  let sheet : Handover String String :=
    { right := inv.right, deal := if mode = 1 then second.id else inv.deal,
      material := .document "D", fromParty := first.move.fromParty,
      toParty := if mode = 2 then "C" else first.move.toParty,
      form := if mode = 3 then some .copy else some .original,
      coversContents := mode != 4, received := if mode = 5 then none else some ⟨10,0⟩ }
  let doc : Requirement String := ⟨.document "D",[.original]⟩
  {inv with requirements := doc :: inv.requirements ++ [doc], handed := sheet :: inv.handed}

def code (o : Obligation String (SupplyAct String)) :=
  match o.content with
  | .refrain _ => 99
  | .perform act =>
    if o.debtor != first.move.fromParty || o.creditor != first.move.toParty ||
        act.right != inv.right || act.deal != inv.deal then 99
    else if act.material == Material.document "D" then 1
    else if act.material == Material.information "I" then 2 else 99

def run (a b : Bool) (early late mode day : Nat) : Except Issue (List Nat) := do
  let c := revise (chain a b)
    [⟨inv.right,"p",⟨5,10⟩,.pay ⟨"арендатор","арендодатель",.money "RUB",early,false⟩⟩,
     ⟨inv.right,"q",⟨11,0⟩,.pay ⟨"арендатор","C",.money "RUB",late,false⟩⟩]
  let t : Moment := ⟨day,0⟩
  let advice ← c.adviceAt t
  let some step ← c.stageFor inv.deal t | throw .conflict
  let os ← (file mode).outstanding c t
  let account := (← c.atTime t).account
  let quantities := os.all fun o => match o.content with
    | .perform act => act.quantity == step.quantity
    | _ => false
  return [step.quantity, account.holderBalance, if advice.notifiedPayee == "C" then 1 else 0,
    advice.missing.length,if quantities then 1 else 0,os.length,(os.map code).foldl (· + ·) 0]

theorem paidMissing : run true true 2000 8000 1 11 = .ok [8000,0,1,0,1,1,1] := by rfl

theorem deliveredUnproved : run false false 2000 8000 0 11 = .ok [8000,0,1,2,1,0,0] := by rfl

theorem bothPending : run true true 2000 8000 0 8 = .ok [8000,8000,1,1,1,2,3] := by rfl

end Obligations.Audit.BookCessionPapers
