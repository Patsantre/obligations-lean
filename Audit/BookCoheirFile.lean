import Audit.BookCoheirRange
namespace Obligations.Audit.BookCoheir
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookApportion BookCoincide
open StatutoryDebt (Holder HeirFact)
open ClaimTransfer.Statutory (Evidence)
open Surety (Moment)


abbrev Expense := ClaimTransfer.Entry String (String × Nat)

structure File where
  event : Death.Event String
  bond : Death.Bond String
  book : Discharge.Book String String
  estate : Death.Estate String String
  cut : Moment
  known : Moment

inductive Failure where
  | opening (why : Death.Issue)
  | expenses (why : ClaimTransfer.Issue)
  | identity | identification | evidence | duplicate | valuation | debtor
  | journal | foreignExpense | overdrawn | noCreditor | noCoheir
  deriving DecidableEq

namespace File
variable (f : File)

def persons := f.estate.heirs.eraseDups
def creditor := f.bond.key.creditor
def accepted := f.persons.filter fun h => decide (h.accepted.atTime f.known = some true)
def people := f.accepted.map HeirFact.person
def others := f.people.filter (fun i => decide (i ≠ f.creditor))

def knownFact (h : HeirFact String) :=
  match h.accepted with
  | .pending => false
  | .decided yes stamp => !f.known.before stamp && (!yes || !stamp.before f.event.when)

def value (i : String) := ((f.accepted.find? fun h => decide (h.person = i)).bind HeirFact.value).getD 0
def used (rows : List Expense) (i : String) :=
  rows.foldl (fun s r => if r.event.1 = i then s + r.event.2 else s) 0

def budget (n : Nat) (rows : List Expense) : Budget :=
  ⟨f.creditor,f.others,n,f.value,used rows⟩

def balance := f.event.opening f.bond .debtor f.book f.cut f.known
def expenses := ClaimTransfer.rowsThrough f.event.id f.event.when f.cut f.estate.otherEstatePayments true
def noPostings := !(f.estate.journal.any fun r => r.right == f.bond.key.duty && !f.cut.before r.time)

def check (rows : List Expense) : Option Failure :=
  if f.creditor = f.bond.key.debtor then some .identity
  else if f.estate.identified.atTime f.known ≠ some true then some .identification
  else if !f.noPostings then some .journal
  else if !(f.persons.all f.knownFact) then some .evidence
  else if !uniqueNames (f.persons.map HeirFact.person) then some .duplicate
  else if f.bond.key.debtor ∈ f.people then some .debtor
  else if f.creditor ∉ f.people then some .noCreditor
  else if f.others = [] then some .noCoheir
  else if !(f.accepted.all fun h => h.value.isSome) then some .valuation
  else if !(rows.all fun r => decide (r.event.1 ∈ f.people)) then some .foreignExpense
  else if !(f.people.all fun i => decide (used rows i ≤ f.value i)) then some .overdrawn
  else none

def read : Except Failure Budget := do
  let n ← f.balance.mapError Failure.opening
  let rows ← f.expenses.mapError Failure.expenses
  if let some bad := f.check rows then throw bad
  return f.budget n rows

def sound (rows : List Expense) :=
  f.creditor ≠ f.bond.key.debtor ∧ f.estate.identified.atTime f.known = some true ∧
  f.noPostings = true ∧ (∀ h ∈ f.persons, f.knownFact h = true) ∧
  distinct (f.persons.map HeirFact.person) ∧ f.bond.key.debtor ∉ f.people ∧
  f.creditor ∈ f.people ∧ f.others ≠ [] ∧
  (∀ h ∈ f.accepted, h.value.isSome = true) ∧ (∀ r ∈ rows, r.event.1 ∈ f.people) ∧
  ∀ i ∈ f.people, used rows i ≤ f.value i

theorem test (p : Prop) [Decidable p] (r : Failure) (x : Option Failure) :
    (if p then some r else x) = none ↔ ¬p ∧ x = none := by split <;> simp_all

theorem check_exact (rows : List Expense) : f.check rows = none ↔ f.sound rows := by
  unfold check sound
  simp only [test]
  simp [names,List.all_eq_true]

theorem read_exact (b : Budget) : f.read = .ok b ↔
    ∃ n rows, f.balance = .ok n ∧ f.expenses = .ok rows ∧ f.sound rows ∧ b = f.budget n rows := by
  cases e : f.balance <;> cases r : f.expenses <;>
    simp [read,e,r,Except.mapError,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw]
  rw [← check_exact]
  cases f.check _ <;> simp [eq_comm]

end File

end Obligations.Audit.BookCoheir
