import Audit.BookPriorityFundTests
import Obligations.CessionAdmission
namespace Obligations.Audit.BookAssent
open ClaimTransfer
variable {K P : Type}
open Admission

def deal (cash knows : Bool) (ed : Edition) : File Nat Nat Nat :=
  {claim := ⟨1,2,3,4,100,cash,.ordinary⟩, opening := ⟨0,0⟩, completeThrough := ⟨10,0⟩,
   proposal := {id := 5,move := ⟨1,2,3,6,⟨5,0⟩⟩,route := .agreement true true,knewOrShouldKnow := knows},
   terms := {edition := ed}}

def exampleCase (cash knows : Bool) (ed : Edition) (required x y : Nat) :
    Admission.Case Nat Nat Nat :=
  {ledger := deal cash knows ed, covenant := .advance 4 required,
   costs := some {currency := 4,debtorIsIndividual := true,fromOldAtOpening := x,fromNewAtOpening := y}}

def read (c : Admission.Case Nat Nat Nat) := do
  let r ← c.review ⟨8,0⟩
  let f ← c.fileThrough ⟨7,0⟩ ⟨8,0⟩
  let a ← (f.atTime ⟨7,0⟩).mapError Admission.Problem.core
  return (r.unpaidAdvance,r.covenantBroken,a.finding,a.holder)

set_option maxRecDepth 8192
set_option maxHeartbeats 600000
theorem advance (cash knows : Bool) (ed : Edition) (n x y : Nat) :
    ((exampleCase cash knows ed n x y).review ⟨8,0⟩).map
      (fun r => (r.unpaidAdvance,r.covenantBroken)) =
    .ok (n-(x+y),decide (n-(x+y) > 0)) := by rfl


def evaluate (cash knows : Bool) (ed : Edition) (due : Nat) (broken : Bool) :=
  let f := deal cash knows ed
  let g := {f with proposal := {f.proposal with outstandingCondition := broken}
                   completeThrough := ⟨7,0⟩}
  ((g.atTime ⟨7,0⟩).mapError Admission.Problem.core).map (fun a => (due,broken,a.finding,a.holder))

theorem via (cash knows : Bool) (ed : Edition) (n x y : Nat) :
    read (exampleCase cash knows ed n x y) =
      evaluate cash knows ed (n-(x+y)) (decide (n-(x+y)>0)) := by rfl

def effect (cash knows : Bool) (ed : Edition) (broken : Bool) : Finding :=
  if !cash && knows && broken then .challengeable (if ed = .book2016 then .former382 else .nonmoney388)
  else .passed

theorem rule (cash knows : Bool) (ed : Edition) (n x y : Nat) :
    let b := decide (n-(x+y)>0)
    read (exampleCase cash knows ed n x y) =
      .ok (n-(x+y),b,effect cash knows ed b,6) := by
  rw [via]
  generalize decide (n-(x+y)>0) = b
  cases b <;> cases cash <;> cases knows <;> cases ed <;> rfl

end Obligations.Audit.BookAssent
