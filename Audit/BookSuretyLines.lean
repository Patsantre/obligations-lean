import Audit.BookSuretyTable
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "H₁" => pair p a b
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport)

theorem clock : (pair p a b).knownThrough.before (pair p a b).cut = false := by
  simp [pair,Moment.before]

theorem valid (ord : b ≤ a) :
    validAt A (BookColumns.plan A T) (stamp cut day xs) r := by
  intro i _
  constructor
  · cases i
    · exact (admissible H₁ other (clock p a b)).1
    · exact (admissible H₁ other (clock p a b)).2
    · exact ord
    · exact (summary_ok out cut day xs).2
  · intro x y _ _ eq
    cases i <;> change x = y at eq <;> rw [eq]

def posted := splitPayment p.suretyPayment.amount a b

def entries (o : Ledger) :=
  BookColumns.accepts A T (stamp cut day xs) r o

theorem lines (ord : b ≤ a) (o : Ledger) :
    (∀ i, entries p out a b other cut day amount xs r o i) ↔
      extendsReport o (fromShares p b other (shares H₁)) ∧
      extendsReport o (fromExecution b (balance H₁ other)) ∧
      extendsReport o (fromRepeat (posted p a b)) ∧
      ∃ n, Witness filingModel (docket out cut day amount xs) n ∧ extendsReport o (fromSuit out n) := by
  have ha := allocation H₁ other (clock p a b)
  have he := closing H₁ other (clock p a b)
  have hp := paid H₁ ord
  constructor
  · intro all
    obtain ⟨x,hx,fx⟩ := all .allocate rfl
    obtain ⟨y,hy,fy⟩ := all .perform rfl
    obtain ⟨z,hz,fz⟩ := all .repeatCash rfl
    have ex := (ha x).mp hx
    have ey := (he y).mp hy
    have ez := (hp z).mp hz
    subst x y z
    exact ⟨fx,fy,fz,all .suit rfl⟩
  rintro ⟨fx,fy,fz,w⟩ i _
  cases i
  · exact ⟨_,(ha _).mpr rfl,fx⟩
  · exact ⟨_,(he _).mpr rfl,fy⟩
  · exact ⟨_,(hp _).mpr rfl,fz⟩
  · exact w

end Obligations.Audit.BookSuretyPayment
