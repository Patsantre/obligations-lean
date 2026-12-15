import Audit.BookSuretyPayment
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)

inductive Tag where | allocate | perform | repeatCash | suit
inductive Key where | credit | excess | repeated | closing | untouched | surviving

abbrev Ledger := Key → Option Nat
abbrev Line := Key → Option (Option Nat)

def fromShares (x : Amounts) : Line
  | .credit => some (some x.first)
  | .excess => some (some (p.suretyPayment.amount - x.total))
  | .closing => some (some (b - x.first))
  | .untouched => some (some (other - x.second))
  | _ => none

def fromExecution (x : Account → Nat) : Line
  | .credit => some (some (b - x (.debt .first)))
  | .excess => some (some (x .unapplied))
  | .closing => some (some (x (.debt .first)))
  | .untouched => some (some (x (.debt .second)))
  | _ => none

def fromRepeat (x : PaymentSplit) : Line
  | .credit => some (some x.creditedFromSurety)
  | .excess => some (some x.excess)
  | .repeated => some (some x.repeated)
  | _ => none

def fromSuit (n : Nat) : Line
  | .credit => some (out.file.journal.getLast?.map (·.amount))
  | .surviving => some (some n)
  | _ => none

def paragraph : Tag → Paragraph
  | .allocate => ⟨.performance,14⟩
  | .perform => ⟨.termination,1⟩
  | .repeatCash => ⟨.security,10⟩
  | .suit => ⟨.security,11⟩

def addr (i : Tag) : Reference Unit Unit :=
  let now : Moment := ⟨p.suretyPayment.day,0⟩
  match i with
  | .suit => ⟨paragraph i,(),(),cut,⟨day,cut.withinDay⟩⟩
  | _ => ⟨paragraph i,(),(),now,now⟩

def anchor (k : Slot (addr p cut day)) : Tag :=
  match number (addr p cut day) k with
  | ⟨.performance,_⟩ => .allocate
  | ⟨.termination,_⟩ => .perform
  | ⟨.security,⟨10,_⟩⟩ => .repeatCash
  | _ => .suit

theorem num (k : Slot (addr p cut day)) :
    number (addr p cut day) k = paragraph (anchor p cut day k) := by
  obtain ⟨k,i,h⟩ := k
  subst k
  cases i <;> rfl

def source : (i : Tag) → BookColumns.Source (Lawsuits Id Party) Key (fun _ => Option Nat) (paragraph i)
  | .allocate => ⟨PUnit.unit,fun _ => (net (pair p a b) other).history,fromShares p b other⟩
  | .perform => ⟨PUnit.unit,fun _ => (tender (pair p a b) other).history,fromExecution b⟩
  | .repeatCash => ⟨PUnit.unit,fun _ => (pair p a b).history,fromRepeat⟩
  | .suit => ⟨PUnit.unit,fun xs => (docket out cut day amount xs).history,fromSuit out⟩

def table : BookColumns.Table (addr p cut day) (Lawsuits Id Party) Key (fun _ => Option Nat) where
  source k := (num p cut day k).symm ▸ source p out a b other cut day amount (anchor p cut day k)
  terms _ _ := ⟨none,.prohibited⟩
  active _ _ := true

end Obligations.Audit.BookSuretyPayment
