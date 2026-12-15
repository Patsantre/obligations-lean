import Audit.BookLifeReview
import Audit.BookTraceLoanNetPrincipal
namespace Obligations.Audit.BookReprice
open Surety Surety.Change BookLife BookFill.ChargeTests
open BookFill.Intake.OriginTrace.Capital
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Edit where
  face : Nat
  consent : Bool
  funded : 1400 ≤ face

def amend (e : Edit) : Amendment :=
  {change e.face e.consent with
    effectiveOn := 6,
    specific := if e.consent then some ⟨6,6⟩ else none}

def facts (e : Edit) : BookLife.Facts := {amendment := some (amend e)}
def view (e : Edit) (d : Nat) := reading (tranche {}).initial (some (amend e)) d d
def protectedFace (e : Edit) := min (view e 7).debtor.principal (view e 7).surety.principal

theorem terms (e : Edit) :
    (view e 7).debtor.principal = e.face ∧
    protectedFace e = if e.consent then e.face else min e.face 2100 := by
  obtain ⟨face,consent,paid⟩ := e
  cases consent <;> simp [protectedFace,view,reading,amend,change,tranche,Bounds.includes,
    Option.any,Option.getD,firstDate] <;> split <;> simp_all <;> omega

theorem preserved (e : Edit) (d : Nat) (h : d < 6) :
    (view e d).debtor.principal = 2100 ∧ (view e d).surety.principal = 2100 := by
  simp only [view,reading,show d < (amend e).effectiveOn from h,if_true]
  exact ⟨rfl,rfl⟩

-- The revised schedule is used only for the assessment after the amendment.
def atFace (n : Nat) : PostedPayments String String :=
  let old := issued.file.loan
  let loan : Security.Installments String String :=
    { old with
      principal := n, schedule := [⟨1,min n 2100⟩,⟨6,n-2100⟩],
      accountsForPrincipal := by simp; omega }
  {issued with file := {issued.file with loan := loan}}

def borrower (e : Edit) := atFace (view e 7).debtor.principal
def book (e : Edit) := atFace (protectedFace e)
def limit (e : Edit) := min 500 (protectedFace e - 1400)

def atDay (e : Edit) (d : Nat) := if d < 6 then issued else borrower e

theorem prior (e : Edit) (d : Nat) (h : d < 6) :
    atDay e d = issued := if_pos h

theorem balance (n : Nat) :
    (BookFill.position (atFace n) 8).balance = n - 1400 ∧
    (BookFill.position (atFace n) 8).due = n - 1400 := by
  change n - 1400 = _ ∧ min (n - 1400) ((0 + min n 2100 + (n-2100)) - 1400) = _
  omega

def raw (n : Nat) :=
  let f := (atFace n).file
  loanDebt f.loan f.status f.calendar 8 f.journal {} limited.demand

theorem raw_eq (n : Nat) :
    raw n = Net.principalDebt issued.file.terms issued.file.loan.id issued.file.loan.creditor
      8 issued.file.journal limited.demand (n-1400) := by
  let val := fun x => Net.principalDebt issued.file.terms issued.file.loan.id issued.file.loan.creditor
    8 issued.file.journal limited.demand x
  have defn : raw n = val (min (BookFill.position (atFace n) 8).due
      ((BookFill.position (atFace n) 7).due - 0)) := rfl
  have sev : (BookFill.position (atFace n) 7).due = (BookFill.position (atFace n) 8).due := rfl
  rw [defn,sev,(balance n).2,Nat.sub_zero,Nat.min_self]

theorem due (n : Nat) :
    (atFace n).file.collectiblePrincipal 8 limited.demand none limited.imputation =
      .ok (min 500 (n-1400)) := by
  let a := issued.file
  have h := Net.amount_principal a.terms a.loan.id a.loan.creditor 8 a.journal limited.demand
    (n-1400) (by rfl)
  have calculated : a.terms.amount 8 [raw n] a.journal = .ok (min 500 (n-1400)) := by
    rw [raw_eq]
    rw [Nat.min_comm 500]
    exact h
  let run := fun z : Except Issue Nat => Except.bind (z.mapError EndIssue.terms)
    (fun x => Except.ok x)
  exact congrArg run calculated

end Obligations.Audit.BookReprice
