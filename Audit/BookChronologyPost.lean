import Audit.BookChronologyRange
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)

-- Explicit fields avoid a crash of the Lean 4.8 interpreter on repeated postings.
@[noinline] def first : RecoveryFile Id Party :=
  let f := p.opening
  let receipt : Receipt Id := ⟨f.loan.id,p.debtorPayment.day,.principal,p.debtorPayment.amount,none⟩
  ⟨f.terms,f.loan,f.status,f.calendar,f.journal ++ [receipt],f.returnedToSurety⟩

theorem first_eq_update : first p =
  {p.opening with journal := p.opening.journal ++
    [⟨p.opening.loan.id,p.debtorPayment.day,.principal,p.debtorPayment.amount,none⟩]} := rfl

def finish (x : PaymentSplit) : PostedPayments Id Party :=
  ⟨x,{first p with journal := (first p).journal ++
    [⟨p.opening.loan.id,p.suretyPayment.day,.principal,x.creditedFromSurety,some p.opening.terms.id⟩]}⟩

def due (f : RecoveryFile Id Party) :=
  f.collectiblePrincipal p.suretyPayment.day p.demand none p.imputation

def pair (a b : Nat) : Assessment RepeatHistory Unit :=
  ⟨⟨p.suretyPayment.amount,a,b⟩,⟨p.suretyPayment.day,0⟩,⟨p.suretyPayment.day,0⟩,()⟩

theorem posted (run : p.post = .ok out) :
    out.file.terms.selects out.file.loan.id out.file.loan.debtor out.file.loan.creditor = true ∧
    ∃ a b, due p p.opening = .ok a ∧ due p (first p) = .ok b ∧
      out = finish p (splitPayment p.suretyPayment.amount a b) := by
  cases sel : p.opening.terms.selects p.opening.loan.id p.opening.loan.debtor p.opening.loan.creditor with
  | false =>
    simp only [ConsecutivePayments.post,sel,Bool.not_false,if_true] at run
    contradiction
  | true =>
    simp only [ConsecutivePayments.post,sel,Bool.not_true,Bool.false_eq_true,if_false] at run
    simp only [bind,pure,Except.bind,Except.pure] at run
    split at run
    · contradiction
    change (do
      let a ← (due p p.opening).mapError NoticeIssue.principalAllocation
      let b ← (due p (first p)).mapError NoticeIssue.principalAllocation
      pure (finish p (splitPayment p.suretyPayment.amount a b))) = Except.ok out at run
    cases ea : due p p.opening <;> rw [ea] at run
    · contradiction
    cases eb : due p (first p) <;> rw [eb] at run
    · contradiction
    rename_i a b
    have e : finish p (splitPayment p.suretyPayment.amount a b) = out := Except.ok.inj run
    exact ⟨e ▸ (show (finish p (splitPayment p.suretyPayment.amount a b)).file.terms.selects
      p.opening.loan.id p.opening.loan.debtor p.opening.loan.creditor = true from sel),a,b,rfl,rfl,e.symm⟩

end Obligations.Audit.BookChronology
