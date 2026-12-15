import Audit.BookDocumentTests
namespace Obligations.Audit.BookFill.Origin
open Consistency Composition BookReadings BookChronology Identity Documents
open IndependentGuarantee.GuarantorLiability (Award Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)
variable {P I : Type} [DecidableEq P] {r : Profile}

structure BankSource (P : Type) [DecidableEq P] where
  ledger : BookBank.Ledger P
  candidate : P
  rates : Interest
  award : Award String P
  checked : BookBank.inspected ledger candidate rates award
  loss : Nat
  established : Option Shares
  bound : loss ≤ ledger.contract.paid
  verified : ∀ s, established = some s → GuaranteeLossConsistency.feasible (BookBank.pockets ledger) loss s

def bankData (b : BankSource P) :=
  BookBankGap.fromLedger b.ledger b.award b.loss b.established b.bound b.verified

def bankKey (b : BankSource P) :=
  let l := b.ledger
  (l.contract.bank,l.contract.id,l.contract.request,l.debt,l.principal,l.beneficiary,BookBank.finalDay l)

structure Source (P : Type) [DecidableEq P] (r : Profile) where
  bank : BankSource P
  court : BookSanctions.Case String P
  reading : court.reading = r
  valid : BookSanctions.valid court
  penalty : Option Nat
  allowed : BookSanctions.allowed court penalty
  difference : Option Int
  book : Identity.Case String P r
  linked : (BookSanctions.account court).ref.contract = book.p.opening.loan.id ∧
    (BookSanctions.account court).ref.debtor = book.p.opening.loan.debtor ∧
    (BookSanctions.account court).ref.creditor = book.p.opening.loan.creditor
  describes : Describes book ⟨penalty,bankData bank,difference⟩
  fee : query book [] bank22 = ⟨bank22,PUnit.unit,BookBankGap.charges (bankData bank)⟩

def courtKey (s : Source P r) :=
  ((BookSanctions.account s.court).ref,s.court.interest.cut,s.court.interest.knownThrough)

def docs (s : Source P r) : Inputs := ⟨s.penalty,bankData s.bank,s.difference⟩

def commonBank (a b : BankSource P) :=
  a.ledger = b.ledger ∧ a.rates = b.rates ∧ a.loss = b.loss ∧ a.established = b.established

theorem data_eq {a b : BankSource P} (same : commonBank a b) : bankData a = bankData b := by
  obtain ⟨l,rates,loss,ev⟩ := same
  have x := a.checked.2.2.2.2.2.2.1
  rw [l,rates,b.checked.2.2.2.2.2.2.1] at x
  have eq := Except.ok.inj x
  unfold bankData BookBankGap.fromLedger
  simp only [l,loss,ev,eq]

variable (src : I → Source P r)
def books (i : I) := (src i).book
def inputs (i : I) := docs (src i)
def reference (i : I) := bankKey (src i).bank
def ties (i j : I) : Topic → Prop
  | .penalty => courtKey (src i) = courtKey (src j)
  | .distribution | .liability => reference src i = reference src j

end Obligations.Audit.BookFill.Origin
