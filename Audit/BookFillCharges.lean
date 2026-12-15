import Audit.BookFillTests
import Audit.BookFineTests
namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party X : Type} {V : X → Type}
variable [DecidableEq Id] [DecidableEq Party]
  (p : ConsecutivePayments Id Party) (q : BookSanctions.Case Id Party)
  (terms : Terms) (xs : Lawsuits Id Party)

def accrual : Paragraph := ⟨.security,1⟩
def relief : Paragraph := ⟨.security,4⟩
def interest : Paragraph := ⟨.liability,3⟩

def types (Id Party : Type) (V : X → Type) : Bool ⊕ Option X → Type
  | .inl _ => Option Nat
  | .inr none => Damages.DefaultInterest.Claims Id Party
  | .inr (some k) => V k

abbrev fields (Id Party : Type) (V : X → Type) := kind (types Id Party V)
abbrev Report (Id Party : Type) (V : X → Type) :=
  ParagraphFields.Report (BookSuretyPayment.Key ⊕ Option (Bool ⊕ Option X)) (Value (fields Id Party V))

def dueBase : Nat → Option Nat
  | 0 => none
  | n+1 => some (n+1)

def fromBase : Option Nat → Option Nat
  | none => some 0
  | some 0 => none
  | some (n+1) => some (n+1)

theorem decode (x : Option Nat) (n : Nat) :
    some n = fromBase x ↔ x = dueBase n := by
  rcases x with _|(_|x) <;> cases n <;> simp [fromBase,dueBase,eq_comm]

def nextBase := (BookSanctions.account q).incident.breachOn (p.suretyPayment.day + 1)

def principal :=
  let f := BookChronology.first p
  (Security.loanPosition (Surety.postedInstallments f.loan f.journal) f.status f.calendar
    p.suretyPayment.day).due

def implied : Option Nat := do
  let next ← fromBase (nextBase p q)
  if next ≤ principal p then some (principal p - next) else none

theorem implied_iff (n : Nat) :
    some n = implied p q ↔ n ≤ principal p ∧ nextBase p q = dueBase (principal p - n) := by
  unfold implied
  rw [← decode]
  cases fromBase (nextBase p q) with
  | none => simp
  | some v =>
    change some n = (if v ≤ principal p then some (principal p - v) else none) ↔ _
    split <;> simp <;> omega

def chargeLine (V : X → Type) (f : Bool → Option (Option Nat)) : Report Id Party V
  | .inl .credit => some (implied p q)
  | .inr (some (.inl k)) => f k
  | _ => none

def tariffItem (V : X → Type) : Item Id Party (fields Id Party V) accrual :=
  ⟨(BookFine.base q).cut,q.interest.knownThrough,⟨Id,inferInstance,Party,PUnit.unit⟩,
    fun _ => (BookFine.base q).history,fun x => chargeLine p q V (BookFine.source q x)⟩

def reviewItem (V : X → Type) : Item Id Party (fields Id Party V) relief :=
  ⟨q.interest.cut,q.interest.knownThrough,PUnit.unit,fun _ => q.terms.court,
    fun x => chargeLine p q V (BookFine.reviewed q x)⟩

def interestLine (V : X → Type) (x : Damages.DefaultInterest.Claims Id Party) : Report Id Party V
  | .inl .credit => some (implied p q)
  | .inr (some (.inr none)) => some x
  | _ => none

def interestItem (V : X → Type) : Item Id Party (fields Id Party V) interest :=
  ⟨q.interest.cut,q.interest.knownThrough,⟨Id,Party,inferInstance,inferInstance,PUnit.unit⟩,
    fun _ => q.interest.history,interestLine p q V⟩

theorem charges_ready (ok : BookSanctions.valid q) :
    ready (tariffItem p q V) terms xs q.reading ∧
    ready (reviewItem p q V) terms xs q.reading ∧
    ready (interestItem p q V) terms xs q.reading := by
  have v := BookFine.valid q ok
  refine ⟨⟨(v .basis rfl).1,?_⟩,⟨(v .review rfl).1,?_⟩,⟨ok.1,?_⟩⟩
  all_goals intro x y _ _ eq; change x = y at eq; rw [eq]

end Obligations.Audit.BookFill
