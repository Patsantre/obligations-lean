import Audit.BookLettersTrace
namespace Obligations.Audit.BookLetters
open ClaimTransfer
variable {K P : Type}

open ClaimTransferExamples (lease)
def first := lease.proposal
def second := {first with id := "B", move :=
  ⟨first.move.right,first.move.debtor,first.move.toParty,"C",⟨7,0⟩⟩}

def msg (p : Proposal String String) (day : Nat) (old : Bool) : Notice String String :=
  { deal := p.id, right := p.move.right, sender := if old then p.move.fromParty else p.move.toParty,
    addressedTo := p.move.debtor, namedCreditor := p.move.toParty, identifiesScope := true,
    form := .signedPaper, sent := p.move.effective, delivery := .received ⟨day,0⟩ }

def chain (a b : Bool) : Series String String (SecurityPayment.Asset String) :=
  { base := {lease with notices := [msg first 10 a,msg second 8 b]}
    subsequent := [{proposal := second}] }

def inv : Inventory String String :=
  {right := first.move.right, deal := first.id, requirements := [⟨.information "I",[]⟩],
   handed := [{ right := first.move.right, deal := first.id, material := .information "I",
                fromParty := first.move.fromParty, toParty := first.move.toParty,
                coversContents := true, received := some ⟨9,0⟩ }]}

def test (a b : Bool) (day : Nat) := do
  let c := chain a b
  let x ← c.adviceAt ⟨day,0⟩
  let y ← inv.outstanding c ⟨day,0⟩
  return (x.notifiedPayee,x.missing,y.length)

set_option maxRecDepth 8192
theorem delayed : test true true 8 = .ok ("C",[first.id],1) ∧
    test true true 9 = .ok ("C",[first.id],0) ∧ test true true 10 = .ok ("C",[],0) := by
  constructor
  · rfl
  constructor <;> rfl
theorem proofNeeded : test false false 10 = .ok ("C",[first.id,second.id],0) := by rfl

end Obligations.Audit.BookLetters
