import Audit.BookFillBondTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

open Security
open Surety (Distribution Balances RecoveryFile)
variable (out : PostedPayments Id Party) (onDay t : Nat) (d : Distribution)

/-- The loan records the creditor's receipt. Only reimbursements enter the
surety's return ledger. The original two transfers keep their provenance. -/
def receive : PostedPayments Id Party :=
  let f := out.file
  let loan := {f.loan with payments := ⟨onDay,d.toCreditor⟩ :: f.loan.payments}
  {out with file := {f with loan := loan, returnedToSurety := f.returnedToSurety ++ [⟨onDay,d.toSurety⟩]}}

def position :=
  loanPosition (Surety.postedInstallments out.file.loan out.file.journal)
    out.file.status out.file.calendar t

private theorem total_cons (l : List RecipientPayment.AmountOnDay) (n : Nat) :
    totalBy (⟨onDay,n⟩ :: l) t = totalBy l t + (if onDay ≤ t then n else 0) := by
  let step := fun (acc : Nat) (e : RecipientPayment.AmountOnDay) =>
    if e.day ≤ t then acc + e.amount else acc
  have shift (xs : List RecipientPayment.AmountOnDay) (m : Nat) :
      xs.foldl step m = m + xs.foldl step 0 := by
    induction xs generalizing m with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,ih (step m x),ih (step 0 x)]
      dsimp [step]
      split <;> omega
  change l.foldl step (step 0 ⟨onDay,n⟩) = l.foldl step 0 + _
  rw [shift]
  dsimp [step]
  split <;> omega

theorem credit_position :
    let k := if onDay ≤ t then d.toCreditor else 0
    (position (receive out onDay d) t).balance = (position out t).balance - k ∧
    (position (receive out onDay d) t).due = (position out t).due - k := by
  let a := Surety.postedInstallments out.file.loan out.file.journal
  let b := {a with payments := ⟨onDay,d.toCreditor⟩ :: a.payments}
  have eq : position (receive out onDay d) t =
      loanPosition b out.file.status out.file.calendar t := rfl
  intro k
  rw [eq]
  have orig : position out t = loanPosition a out.file.status out.file.calendar t := rfl
  rw [orig]
  cases out.file.status with
  | binding =>
    simp [b,loanPosition,Installments.position,Installments.positionAfterReturns,total_cons,k]
    split <;> omega
  | invalid term =>
    simp [b,loanPosition,Installments.position,Installments.positionAfterReturns,total_cons,k]
    repeat' split
    all_goals simp [Nat.sub_sub]

theorem credit_returns :
    (receive out onDay d).file.unreimbursed t =
      out.file.unreimbursed t - (if onDay ≤ t then d.toSurety else 0) := by
  have eq : (receive out onDay d).file.paid t = out.file.paid t := rfl
  unfold Surety.RecoveryFile.unreimbursed
  rw [eq]
  simp [receive,totalBy,List.foldl_append,List.foldl]
  split <;> omega

end Obligations.Audit.BookFill
