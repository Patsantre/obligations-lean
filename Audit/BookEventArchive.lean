import Audit.BookEventPayments
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}
open Origin Documents
open IndependentGuarantee.GuarantorLiability (Interest)
open IndependentGuarantee.BeneficiaryLiability (Shares)

structure BankEntry (P : Type) where
  ledger : BookBank.Ledger P
  rates : Interest
  loss : Nat
  established : Option Shares

def raw (b : BankSource P) : BankEntry P := ⟨b.ledger,b.rates,b.loss,b.established⟩
def bankId (b : BankEntry P) :=
  let l := b.ledger
  (l.contract.bank,l.contract.id,l.contract.request,l.debt,l.principal,l.beneficiary,BookBank.finalDay l)
def courtId (q : BookSanctions.Case String P) :=
  ((BookSanctions.account q).ref,q.interest.cut,q.interest.knownThrough)

abbrev BankId (P : Type) := P × String × String × String × P × P × Moment
structure Archive (P : Type) where
  journal : Journal String P
  banks : List (BankEntry P)
  courts : List (BookSanctions.Case String P)
  amounts : List (BankId P × Int)

variable (a : Archive P)
def bankAt (k : BankId P) := unique (a.banks.filter fun b => decide (bankId b = k))
def courtAt (k : Damages.Ref String P × Moment × Moment) :=
  unique (a.courts.filter fun q => decide (courtId q = k))
def amountAt (k : BankId P) :=
  unique (a.amounts.filterMap fun row => if row.1 = k then some row.2 else none)

structure FromArchive (s : Source P r) : Prop where
  payment : recorded a.journal s.book
  bank : bankAt a (bankKey s.bank) = some (raw s.bank)
  court : courtAt a (courtKey s) = some s.court
  observed : ∀ n, s.difference = some n → amountAt a (bankKey s.bank) = some n

variable (src : I → Source P r)
theorem same_bank (read : ∀ i, FromArchive a (src i)) : sameLedgers src := by
  intro i j key
  have x := (read i).bank
  change bankKey (src i).bank = bankKey (src j).bank at key
  rw [key,(read j).bank] at x
  exact BankEntry.mk.inj (Option.some.inj x).symm

theorem same_court (read : ∀ i, FromArchive a (src i)) (i j : I)
    (key : courtKey (src i) = courtKey (src j)) : (src i).court = (src j).court := by
  have x := (read i).court
  rw [key,(read j).court] at x
  exact (Option.some.inj x).symm

end Obligations.Audit.BookFill.Events
