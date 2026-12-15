import Audit.CreditOperationBalance
namespace Obligations.Audit.CreditOperationReview
open CreditOperationBalance CreditOperations BatchCounterBands BatchCounterSeries BatchCounterCredit
open BatchCounterCreditJoint BatchCounterAsOf BatchCounterTotals
open BatchSetoffSeries (File)
open Discharge Surety
variable {P Q R : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (t : Moment) (vs : List (Posting P))

def inScope (d : Duty String P) :=
  d.case.interruptions.isEmpty && d.case.barriers.isEmpty && d.case.schedule.paid.isEmpty &&
    d.case.schedule.opens.before t

theorem scope (d : Duty String P) :
    inScope t d = true ↔ ConfirmedCoverage.Plain d.case t ∧ d.case.schedule.opens ≠ t := by
  have empty {A : Type} (xs : List A) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  simp only [inScope,Bool.and_eq_true,empty,PaymentCreditParts.earlier t d.case.schedule.opens,
    ConfirmedCoverage.Plain,Delay.Side.reached,Bool.not_eq_true]
  simp [and_assoc,and_left_comm,and_comm]

def review : Except (Damages.Issue String) (Option Nat) := do
  let d ← b.findDuty k
  if !inScope t d then return none
  let r ← assess b k t vs
  return r.residual

def certified :=
  ∀ n, review b k t vs = .ok (some n) →
    ∃ r, assess b k t vs = .ok r ∧ r.balance ∧ r.unlinked = 0 ∧ n = r.unused ∧
      r.credited + n = r.recorded ∧ separate (CreditOperationParts.operations b k t)

theorem sound (valid : law b t vs) : certified b k t vs := by
  intro n run
  rw [review] at run
  obtain ⟨d,found,rest⟩ := (LedgerInsert.seq ..).mp run
  cases h : inScope t d with
  | false => simp [h,pure,Except.pure] at rest
  | true =>
    simp only [h,Bool.not_true,Bool.false_eq_true,if_false,LedgerRow.pureStep] at rest
    obtain ⟨r,ok,out⟩ := (LedgerInsert.seq ..).mp rest
    obtain ⟨one,e,c,find,_,_,_,lawful⟩ := CreditOperationBalance.exact b k t vs valid r ok
    cases Except.ok.inj (found.symm.trans find)
    obtain ⟨plain,start⟩ := (scope t d).mp h
    have bal := lawful plain start
    have eq : r.residual = some n := Except.ok.inj out
    obtain ⟨complete,same⟩ := (residual_iff r bal n).mp eq
    exact ⟨r,ok,bal,complete,same,by unfold Breakdown.balance at bal; omega,one⟩

theorem both (f : File P Q R) (dir : Directory P) (hs : List (Instruction P))
    (all : allCredits f dir hs vs b) (day : Nat) :
    certified b k ⟨day,0⟩ (through day vs) ∧
    ∃ early, snapshot f dir hs day = some early ∧ certified early k ⟨day,0⟩ (through day vs) := by
  obtain ⟨full,early,eq,subset⟩ := all day
  exact ⟨sound _ _ _ _ full,early,eq,sound _ _ _ _ subset⟩

end Obligations.Audit.CreditOperationReview
