import Audit.BookIntakeExact
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open DebtAssumption

structure Route (Party : Type) where
  id : String
  debtor : Party
  holder : Party
  opening : Moment
  amount : Nat
  change : BookCash.Shift String Party
  estate : BookCash.Estate String Party

variable (z : Route Party)
local notation "U" => z.change
local notation "E" => z.estate

def raw (path : DebtPath Party) : Route Party :=
  ⟨path.id,path.debtor,path.holder,path.opening,path.amount,path.change,path.estate⟩

def initial : DebtPath Party :=
  ⟨z.id,z.debtor,z.holder,z.opening,z.amount,U,
    {account := PluralObligation.Account.start _},{finding := .noConsent},z.opening,E⟩

theorem initial_file (path : DebtPath Party) : pathFile (initial (raw path)) = pathFile path := rfl

def dates :=
  decide (0 < z.amount ∧ z.opening.before (U).signed = true ∧
    (U).known.before (U).cut = false ∧ z.debtor ≠ z.holder ∧ z.debtor ≠ (U).incoming ∧
    z.holder ≠ (U).incoming ∧
    ((U).consent.map (fun t => t.before (U).signed)).getD false = false ∧
    (U).cut.before (E).occurred = true ∧ (E).cut.before (E).occurred = false ∧
    (E).known.before (E).cut = false ∧ (E).accepted.before (E).occurred = false ∧
    (E).known.before (E).accepted = false ∧ (E).heir ≠ z.holder ∧ (E).heir ≠ (U).incoming ∧
    ((E).payments ++ (E).other).all (fun y =>
      !y.time.before (E).occurred && !(E).cut.before y.time) = true ∧
    BookWires.once (((U).journal.map ClaimTransfer.Entry.id) ++
      ((E).payments ++ (E).other).map BookCash.Paid.id) = true ∧
    (U).journal.all (fun e => e.right == z.id && z.opening.before e.time &&
      !(U).cut.before e.time) = true)

def route : Option (DebtPath Party) :=
  if dates z then
    ((pathFile (initial z)).atTime (U).cut (U).known).toOption.bind fun pair =>
    if pair.2.mode = .replacement then
      pair.2.effective.bind fun time =>
        some ⟨z.id,z.debtor,z.holder,z.opening,z.amount,U,pair.1,pair.2,time,E⟩
    else none
  else none

theorem consent_iff (opt : Option Moment) (time : Moment) :
    (opt.map (fun t => t.before time)).getD false = false ↔
      ∀ t, opt = some t → t.before time = false := by
  cases opt <;> simp

end Obligations.Audit.BookFill.Intake
