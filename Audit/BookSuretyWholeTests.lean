import Audit.BookSuretyWhole
import Audit.BookSuretyExamples
namespace Obligations.Audit.BookSuretyPayment
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open Surety SuretyConsistency
open Paragraphs RegistryIdentity BookReadings BookChronology
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
  (a b other : Nat) (cut : Moment) (day amount : Nat)
variable {X : Type} {V : X → Type}
variable (d : Rest Id Party V)
local notation "A" => addr p cut day
local notation "T" => table p out a b other cut day amount
local notation "W" => whole p out a b other cut day amount d
local notation "R" => refsAt (location p cut day d)
variable (xs : Lawsuits Id Party) (r : Profile)
open ParagraphFields (extendsReport Outcome)

open IdentityCompact (thin recordAt)

theorem one_column
    (test : completeTest (location p cut day d) (BookColumns.plan R W) r
      (stamp cut day xs) [()] [.inl .credit]) : matchesLast p out b := by
  obtain ⟨_,o,fit⟩ := test
  obtain ⟨x,hx,fx⟩ := fit (paragraph .allocate,())
    ((member _ _ _).mpr (.head _)) rfl
  obtain ⟨n,_,fn⟩ := fit (paragraph .suit,())
    ((member _ _ _).mpr (.head _)) rfl
  have eq := (allocation (pair p a b) other (clock p a b) x).mp hx
  subst x
  have e : o (.inl (.inl .credit)) = some (min p.suretyPayment.amount b) :=
    fx _ _ (by simp [thin,recordAt]; rfl)
  have f : o (.inl (.inl .credit)) = out.file.journal.getLast?.map (·.amount) :=
    fn _ _ (by simp [thin,recordAt]; rfl)
  exact f.symm.trans e

theorem whole_output (ord : b ≤ a) (o : Full V) :
    (∃ rows, Witness (registry R (BookColumns.plan R W) (fun _ => True)) (assess (stamp cut day xs) r) (o,rows)) ↔
      (matchesLast p out b ∧ ∃ n, (lo amount (summaryOf out cut day xs) ≤ n ∧
        n ≤ hi amount (summaryOf out cut day xs)) ∧ read o = record p a b other n) ∧
        extraFit p out a b other cut day amount d xs r o := by
  unfold registry
  rw [RegistryIdentity.exact,BookColumns.joint,whole_exact,exact_result _ _ _ _ _ _ _ _ _ _ ord]
  simp only [docket,range]

namespace Tests
open BookChronology.Tests
theorem reject (d : Rest Nat String V) (other : Nat) (files : Lawsuits Nat String) :
    ¬completeTest (location large BookChronology.Tests.cut 13 d)
      (BookColumns.plan _ (whole large BookChronology.Tests.out 100 40 other BookChronology.Tests.cut 13 0 d))
      sarbash (stamp BookChronology.Tests.cut 13 files) [()] [.inl .credit] := by
  intro test
  have h := one_column large BookChronology.Tests.out 100 40 other BookChronology.Tests.cut 13 0 d files sarbash test
  have bad : (20 : Nat) = 40 := Option.some.inj h
  contradiction

end Tests
end Obligations.Audit.BookSuretyPayment
