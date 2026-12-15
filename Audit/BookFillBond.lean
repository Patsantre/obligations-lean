import Audit.BookFillActorTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

open SuretyConsistency
variable (hearing : Surety.Hearing Id Party) (out : PostedPayments Id Party)
  (pool : Surety.Balances) (cash : Nat) (r : Profile)

def bondRoot : Paragraph := ⟨.security,5⟩
def saleRoot : Paragraph := ⟨.security,9⟩

def bondAt : Assessment (SuretyConsistency.History Id Party) Unit :=
  let j := first p
  let d := Surety.loanDebt j.loan j.status j.calendar p.suretyPayment.day j.journal {} p.demand
  ⟨⟨j.terms,[d],j.journal,none,hearing⟩,whenPaid p,whenPaid p,()⟩

def collectible (result : Except Surety.Issue Nat) : Except Surety.EndIssue Nat := do
  let n ← result.mapError Surety.EndIssue.terms
  match p.imputation with
  | .unsecuredFirst => return n
  | .securedFirstByAgreement =>
    return min n (← (first p).principalParts p.suretyPayment.day p.imputation).secured

def heard := (first p).collectiblePrincipal p.suretyPayment.day p.demand (some hearing) p.imputation

theorem bond_result {y} (h : Witness SuretyConsistency.model (bondAt p hearing) y) :
    collectible p y.result = heard p hearing := by
  let a := (bondAt p hearing).history
  let n := a.terms.amount p.suretyPayment.day a.debts a.receipts none (some hearing)
  have e : n = y.result := h.2 () (hearing.debtorPosition,hearing.contractualBan) (.amount n) rfl
  rw [← e]
  unfold heard Surety.RecoveryFile.collectiblePrincipal collectible
  cases p.imputation <;> rfl

def saleAt : Assessment ProceedsHistory Surety.Priority :=
  ⟨⟨pool,cash,p.suretyPayment.day⟩,whenPaid p,whenPaid p,choose r terms .priority⟩

def payout := (pool.distribute cash (choose r terms .priority)).toOption

theorem sale_valid : proceedsModel.admissible (saleAt p terms pool cash r) :=
  ⟨by simp [saleAt,whenPaid,Surety.Moment.before],Nat.le_refl _⟩

theorem sale_result {y} (h : Witness proceedsModel (saleAt p terms pool cash r) y) :
    y = payout terms pool cash r := by
  unfold payout
  cases e : pool.distribute cash (choose r terms .priority) with
  | ok d => exact h.2 () () (.posted d) e
  | error err =>
    cases y with
    | none => rfl
    | some d =>
      have law := h.1
      change d.toCreditor + d.toSurety + d.surplus = cash ∧
        d.toCreditor + d.remaining.originalCreditor = pool.originalCreditor ∧
        d.toSurety + d.remaining.surety = pool.surety ∧
        d.surplus = cash - (pool.originalCreditor + pool.surety) ∧
        (match (choose r terms .priority : Surety.Priority) with
        | .originalFirst => d.toCreditor = min cash pool.originalCreditor
        | .agreed share => d.toSurety = share) at law
      generalize choose r terms .priority = pr at e law
      change Surety.Priority at pr
      cases pr <;> simp [Surety.Balances.distribute,pure,Except.pure] at e law
      all_goals split at e <;> first | contradiction | omega

end Obligations.Audit.BookFill
