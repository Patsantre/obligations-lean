import Audit.BookRemediesWork
import Audit.BookFillWorkLaw
namespace Obligations.Audit.BookRemedies
open ChoiceOfPerformance Consistency Composition

open BookFill BookElection
variable {P : Type} [DecidableEq P]
  (job : WorkCase P) (y : (workBlock P).values)

inductive Reading where
  | alternative | facultative
  deriving DecidableEq

def result (z : (workBlock P).values) : Reading → Option (Content Act)
  | .alternative => z .choice
  | .facultative => z .substitute

def separate (z : (workBlock P).values) := ∀ i j, result z i = result z j → i = j

theorem distinct (wc : workConclusions job y) : separate y := by
  have ne : y .choice ≠ y .substitute := by
    rw [wc.2.1,wc.2.2.1]
    exact fun e => (pair job.file).distinct (Option.some.inj e.symm)
  intro i j
  cases i <;> cases j
  · exact fun _ => rfl
  · exact fun e => False.elim (ne e)
  · exact fun e => False.elim (ne e.symm)
  · exact fun _ => rfl

theorem report_exact {K : Type} (tag : Reading → K) (wc : workConclusions job y) :
    (∃ write : K → Option (Content Act), ∀ i, write (tag i) = result y i) ↔
      tag .alternative ≠ tag .facultative := by
  constructor
  · rintro ⟨write,ok⟩ same
    have e := distinct job y wc .alternative .facultative
      ((ok _).symm.trans ((congrArg write same).trans (ok _)))
    cases e
  intro ne
  letI := Classical.typeDecidableEq K
  refine ⟨fun k => if k = tag .alternative then y .choice else y .substitute,?_⟩
  intro i
  cases i <;> simp [result,Ne.symm ne]

theorem remedy_scope (wc : workConclusions job y) (item : Content Act) :
    ((y .retained).2 (job.file.seller,job.file.buyer,item) ↔
      result y .alternative = some item ∧
        (hearing job.file job.hearing).BasisForCoercion) ∧
    ((y .retained).2 (job.file.seller,job.file.buyer,item) →
      result y .facultative ≠ some item) := by
  have eq := wc.2.2.2.2.1 item
  constructor
  · rw [eq,result,wc.2.1,Option.some.injEq,eq_comm]
  intro yes e
  have diff := distinct job y wc .alternative .facultative
  have a : result y .alternative = some item := by rw [result,wc.2.1,(eq.mp yes).1]
  cases diff (a.trans e.symm)

end Obligations.Audit.BookRemedies
