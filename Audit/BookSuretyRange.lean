import Audit.BookSuretyLines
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

def record (n : Nat) : Ledger
  | .credit => some (min p.suretyPayment.amount b)
  | .excess => some (p.suretyPayment.amount - min p.suretyPayment.amount b)
  | .repeated => some (min p.suretyPayment.amount a - min p.suretyPayment.amount b)
  | .closing => some (b - min p.suretyPayment.amount b)
  | .untouched => some other
  | .surviving => some n

def matchesLast := out.file.journal.getLast?.map (·.amount) = some (min p.suretyPayment.amount b)

theorem reports (n : Nat) (ok : matchesLast p out b) :
    let o := record p a b other n
    extendsReport o (fromShares p b other (shares H₁)) ∧
    extendsReport o (fromExecution b (balance H₁ other)) ∧
    extendsReport o (fromRepeat (posted p a b)) ∧
    extendsReport o (fromSuit out n) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|_|_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
  · rintro (_|_|_|_|_|_) v h
    · have eq : min p.suretyPayment.amount b = b - (b - min p.suretyPayment.amount b) := by omega
      exact (congrArg some eq).trans (Option.some.inj h)
    all_goals first | exact Option.some.inj h | cases h
  · rintro (_|_|_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
  · rintro (_|_|_|_|_|_) v h
    · exact Eq.trans (Eq.symm ok) (Option.some.inj h)
    all_goals first | exact Option.some.inj h | cases h

def possible (o : Ledger) :=
  ∃ rows, Witness (registry A (BookColumns.plan A T) (fun _ => True)) (assess (stamp cut day xs) r) (o,rows)

theorem exact_result (ord : b ≤ a) (o : Ledger) :
    possible p out a b other cut day amount xs r o ↔
      matchesLast p out b ∧ ∃ n, Witness filingModel (docket out cut day amount xs) n ∧
        o = record p a b other n := by
  unfold possible registry
  rw [RegistryIdentity.exact,BookColumns.joint]
  refine (lines p out a b other cut day amount xs r ord o).trans ?_
  constructor
  · rintro ⟨fx,fy,fz,n,w,fn⟩
    have e : o .credit = some (min p.suretyPayment.amount b) := fx .credit _ rfl
    have m : o .credit = out.file.journal.getLast?.map (·.amount) := fn .credit _ rfl
    refine ⟨m.symm.trans e,n,w,?_⟩
    funext k
    cases k
    · exact e
    · exact fy .excess _ rfl
    · exact fz .repeated _ rfl
    · exact fy .closing _ rfl
    · exact fx .untouched _ rfl
    · exact fn .surviving _ rfl
  rintro ⟨ok,n,w,rfl⟩
  obtain ⟨h,g,v,q⟩ := reports p out a b other n ok
  exact ⟨h,g,v,n,w,q⟩

end Obligations.Audit.BookSuretyPayment
