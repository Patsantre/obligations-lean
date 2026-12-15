import Audit.BookIntakeInspected
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open IndependentGuarantee BookBank
open IndependentGuarantee.GuaranteeResponse IndependentGuarantee.GuarantorLiability
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Origin
open IndependentGuarantee.BeneficiaryLiability (Shares)

structure BankFile (Party : Type) where
  ledger : BookBank.Ledger Party
  candidate : Party
  rates : Interest
  award : Award String Party
  loss : Nat
  established : Option Shares

def unpack (b : BankSource Party) : BankFile Party :=
  ⟨b.ledger,b.candidate,b.rates,b.award,b.loss,b.established⟩

namespace BankFile
variable (b : BankFile Party)

def verified :=
  BookBank.inspected b.ledger b.candidate b.rates b.award ∧ b.loss ≤ b.ledger.contract.paid ∧
  ∀ s, b.established = some s → GuaranteeLossConsistency.feasible (BookBank.pockets b.ledger) b.loss s

def sharesTest :=
  let p := BookBank.pockets b.ledger
  match b.established with
  | none => true
  | some s => decide (s.total = b.loss ∧ s.bank ≤ p.bank ∧ s.principal ≤ p.principal ∧ s.surety ≤ p.surety)

def check := inspection b.ledger b.candidate b.rates b.award &&
  decide (b.loss ≤ b.ledger.contract.paid) && sharesTest b

theorem check_exact : b.check = true ↔ b.verified := by
  simp only [check,verified,Bool.and_eq_true,inspection_exact,decide_eq_true_iff,and_assoc]
  cases h : b.established <;> simp [sharesTest,h,GuaranteeLossConsistency.feasible]

def make (valid : b.verified) : BankSource Party :=
  ⟨b.ledger,b.candidate,b.rates,b.award,valid.1,b.loss,b.established,valid.2.1,valid.2.2⟩

def read : Option (BankSource Party) :=
  if h : b.check = true then some (b.make (b.check_exact.mp h)) else none

theorem read_unpack (x : BankSource Party) : (unpack x).read = some x := by
  have ok : (unpack x).verified := ⟨x.checked,x.bound,x.verified⟩
  rw [read,dif_pos ((unpack x).check_exact.mpr ok)]
  rfl

theorem read_exact (x : BankSource Party) : b.read = some x ↔ unpack x = b := by
  constructor
  · unfold read
    split
    · intro h
      cases h
      rfl
    intro h
    contradiction
  rintro rfl
  exact read_unpack x

end BankFile

end Obligations.Audit.BookFill.Intake
