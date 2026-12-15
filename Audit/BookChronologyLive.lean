import Audit.BookChronologyHistory
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (p : ConsecutivePayments Id Party) (out : PostedPayments Id Party)
open Paragraphs RegistryIdentity BookReadings
variable (a b : Nat) (cut : Moment) (day amount : Nat)
local notation "s₀" => base p out a b cut day amount
local notation "L" => live p out a b cut day amount
variable (xs : Lawsuits Id Party) (r : Profile)

theorem live_exact (o : Sheet) :
    common (refs s₀) (data _ L) (assess (stamp cut day xs) r) o ↔ ∃ x n, Witness repeatModel (pair p a b) x ∧ Witness filingModel (docket out cut day amount xs) n ∧
      (s₀).last = some x.creditedFromSurety ∧ o = sheet x n := by
  obtain ⟨e₁,e₂⟩ := recorded p out a b cut day amount xs r
  constructor
  · intro all
    obtain ⟨x,wx,fit⟩ := all (index (refs s₀) false) ⟨_,rfl,rfl⟩
    obtain ⟨n,wn,fit'⟩ := all (index (refs s₀) true) ⟨_,rfl,rfl⟩
    rw [e₁] at wx
    rw [e₂] at wn
    change PaymentSplit at x
    change Nat at n
    have left := fit false rfl rfl
    have right := fit' true rfl rfl
    have credit : o .credit = some x.creditedFromSurety := left .credit _ rfl
    have last : o .credit = (s₀).last := right .credit _ rfl
    refine ⟨x,n,wx,wn,last.symm.trans credit,?_⟩
    funext k
    cases k
    · exact credit
    · exact left .excess _ rfl
    · exact left .repeated _ rfl
    · exact right .surviving _ rfl
  rintro ⟨x,n,wx,wn,eq,rfl⟩
  rw [← e₁] at wx
  rw [← e₂] at wn
  rintro _ ⟨i,rfl,_⟩
  cases i
  · refine ⟨x,wx,?_⟩
    rintro (_|_) e _
    · change ParagraphFields.extendsReport _ (earlier x)
      rintro (_|_|_|_) v h <;> first | exact Option.some.inj h | cases h
    · have bad : (11 : Nat) = 10 := congrArg (fun u => (number (refs s₀) u).2.val) e
      contradiction
  · refine ⟨n,wn,?_⟩
    rintro (_|_) e _
    · have bad : (10 : Nat) = 11 := congrArg (fun u => (number (refs s₀) u).2.val) e
      contradiction
    change ParagraphFields.extendsReport _ (later s₀ n)
    rintro (_|_|_|_) v h
    · exact eq.symm.trans (Option.some.inj h)
    all_goals first | exact Option.some.inj h | cases h


end Obligations.Audit.BookChronology
