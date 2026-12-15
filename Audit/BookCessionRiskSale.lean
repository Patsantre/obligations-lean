import Audit.BookCessionRiskRule
namespace Obligations.Audit.BookCessionRisk
open ClaimTransfer
open Surety (Moment)
open ClaimTransfer.Warranty
variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def b := AssignmentSettlementExamples.automobile
def right := b.rights.head?.get (by decide)
def t (day : Nat) : Moment := ⟨day,18⟩
def sale (paid : Nat) (invalid : Bool) : Case String String String :=
  let id := right.claim.id
  let wire := Entry.mk id "доплата" (t 19) (Posting.pay (Key := String)
    ⟨right.claim.debtor,b.contract.assignee,right.claim.item,paid,false⟩)
  {book := {b with contract := {b.contract with description := {selection := .named id}},
                   evidence := [], history := {b.history with payments := [wire]}},
   deal := b.contract.id,version := b.contract.version,right := id,inventoryThrough := t 25,
   facts := if invalid then
     [⟨b.contract.id,b.contract.version,id,.invalid "X",t 5,t 8⟩] else []}

def refund : Remedies String String String :=
  {deal := b.contract.id, version := b.contract.version,right := right.claim.id,
   seller := b.contract.assignor,buyer := b.contract.assignee,currency := right.claim.item,
   completeThrough := t 25,assessment := some ⟨.invalid "X",t 8,t 8,.allForSingleRight⟩}

def quote (paid : Nat) (invalid : Bool) :=
  ((sale paid invalid).recovery refund (t 21) (t 25)).map fun r => (r.returnDue,r.lossDue)

theorem title (paid : Nat) :
    (sale paid false).review (t 21) (t 25) = .ok ⟨.reviewed,[],[]⟩ ∧
    (sale paid true).review (t 21) (t 25) = .ok ⟨.reviewed,[(.invalid "X",⟨7,10⟩)],[]⟩ := by
  constructor <;> rfl

theorem contrast (paid : Nat) :
    quote paid false = .ok (0,0) ∧ quote paid true = .ok (7000,0) := by
  constructor <;> rfl

end Obligations.Audit.BookCessionRisk
