import Audit.BookRevisitRefine
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))

structure Notice (K : Type) where
  paid : Moment
  known : Moment
  payer : Reimburser
  demand : K
  value : Nat

def entered (n : Notice K) : Row K := ⟨n.paid,n.payer,some n.demand,n.value⟩
def visible (n : Notice K) (cut asOf : Moment) :=
  byTime n.paid cut && byTime n.known asOf

def view (cut asOf : Moment) : List (Notice K) → List (Row K)
  | [] => old
  | n::ns => if visible n cut asOf then entered n :: view cut asOf ns else view cut asOf ns

theorem stable_free (cut asOf : Moment) (ns : List (Notice K)) :
    free (view old cut asOf ns) = free old := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [view];split <;> simp [free,entered,ih]

theorem grows (cut a b : Moment) (le : b.before a = false) (ns : List (Notice K)) :
    refines (view old cut a ns) (view old cut b ns) := by
  refine ⟨(stable_free ..).trans (stable_free ..).symm,fun t i => ?_⟩
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    have step : visible n cut a = true → visible n cut b = true := by
      simp [visible,byTime]
      exact fun paid known => ⟨paid,DatedObservations.le_trans known le⟩
    rw [view,view]
    cases ea : visible n cut a <;> cases eb : visible n cut b
    · exact ih
    · simp [direct,tally] at ih ⊢;split <;> omega
    · simp [ea,eb] at step
    simp [direct,tally] at ih ⊢
    split <;> omega

theorem onset (cut a : Moment) (ns : List (Notice K)) :
    refines old (view old cut a ns) := by
  refine ⟨(stable_free ..).symm,fun t i => ?_⟩
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    rw [view]
    split
    · simp [direct,tally] at ih ⊢;split <;> omega
    exact ih

end Obligations.Audit.BookRevisit
