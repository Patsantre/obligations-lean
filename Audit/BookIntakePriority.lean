import Audit.BookIntakeReady
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open IntercreditorConsistency
variable (a : Assessment IntercreditorConsistency.History Unit)

def priorityTest :=
  decide (a.knownThrough.before a.cut = false ∧ a.cut.before a.history.received = false) &&
  a.history.transfers.all (fun r => decide (r.1.before a.history.received = false)) &&
  decide ((posted a.history a.cut).foldr (fun n rest => n + rest) 0 ≤ a.history.share)

private theorem fold_equiv (f : List Nat → Nat) (zero : f [] = 0)
    (step : ∀ x xs, f (x :: xs) = x + f xs) (rows : List Nat) (n : Nat) :
    (rows.foldr (fun x y => x+y) 0 ≤ n) ↔ f rows ≤ n := by
  have eq : rows.foldr (fun x y => x+y) 0 = f rows := by
    induction rows with
    | nil => exact zero.symm
    | cons x xs ih => rw [List.foldr,ih,step]
  rw [eq]

theorem priority_exact : priorityTest a = true ↔ IntercreditorConsistency.allocation.admissible a := by
  simp only [priorityTest,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,IntercreditorConsistency.allocation,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply fold_equiv
  · rfl
  · intro x xs; rfl

end Obligations.Audit.BookFill.Intake
