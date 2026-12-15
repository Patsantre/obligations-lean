import Audit.BookBondTransfer
import Audit.BookFillFinalTests
import Audit.BookPositiveFamily
namespace Obligations.Audit.BookBond
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties Confusion
open Surety (Moment)
variable {P : Type}

open BookCashExitTests (account)
open BookExit (secured t)
def paper := secured account "дополнительный" "старший"

def taken : BondPosition String :=
  ⟨"дополнительный",5,2,some ⟨"Д","дополнительный",.perform 5⟩,none⟩

def sold : BondPosition String :=
  ⟨"старший",5,2,some ⟨"Д","старший",.perform 5⟩,some ⟨"дополнительный","старший",.perform 2⟩⟩

theorem events :
    paper.atTime (t account 3) = .ok taken ∧ paper.atTime (t account 4) = .ok sold :=
  ⟨rfl,rfl⟩

def faithful (o : BondPosition String) :=
  ∃ r : Relation String Nat (Present o), ∀ q, right r q ↔ active o q

theorem history :
    faithful taken ∧ faithful sold ∧
    taken.coveredDue = sold.coveredDue ∧ 0 < taken.coveredDue ∧
    (∀ q, ¬ serves taken .security q) ∧
    serves taken .issuer ⟨"дополнительный","Д",.perform 5⟩ ∧
    serves sold .security ⟨"старший","дополнительный",.perform 2⟩ ∧
    serves sold .issuer ⟨"старший","Д",.perform 5⟩ ∧
    (∀ q, active sold q → q.claimant = "старший") := by
  have t1 := parties_distinct _ _ _ (read _ _ _ _ events.1)
  have t2 := parties_distinct _ _ _ (read _ _ _ _ events.2)
  refine ⟨(representation _).mpr ⟨t1,⟨⟨(.issuer,⟨"Д","дополнительный",.perform 5⟩),rfl⟩⟩⟩,
    (representation _).mpr ⟨t2,⟨⟨(.issuer,⟨"Д","старший",.perform 5⟩),rfl⟩⟩⟩,
    rfl,by decide,?_,⟨⟨"Д","дополнительный",.perform 5⟩,rfl,rfl,rfl,rfl⟩,
    ⟨⟨"дополнительный","старший",.perform 2⟩,rfl,rfl,rfl,rfl⟩,
    ⟨⟨"Д","старший",.perform 5⟩,rfl,rfl,rfl,rfl⟩,?_⟩
  · rintro q ⟨x,m,_⟩
    cases m
  rintro q ⟨k,x,m,e,_⟩
  cases k <;> cases m <;> exact e

def erroneous : BondPosition String :=
  {taken with againstSurety := some ⟨"дополнительный","дополнительный",.perform 2⟩}

theorem counterexample : ¬faithful erroneous := by
  intro h
  have sep := ((representation _).mp h).1
  exact sep .security ⟨"дополнительный","дополнительный",.perform 2⟩ rfl rfl

open BookFill BookFill.Intake BookPositive BookSetoffIntake
theorem from_answer {T : Type} [DecidableEq T] (a : BookSemantic.Input)
    (file : File String) (e : Evidence String T) (x : FinalAnswers String)
    (h : solves (revise (before a) file) e terms x) : x .title = taken := by
  have observed : paper.atTime (t account 3) = .ok (x .title) :=
    (h.2.1 .title ⟨by decide,by decide⟩).1.1
  exact Except.ok.inj (observed.symm.trans events.1)

end Obligations.Audit.BookBond
