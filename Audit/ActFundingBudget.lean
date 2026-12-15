import Audit.ActFundingLimit

namespace Obligations.Audit.ActFunding
open Consistency Composition ActPaymentModel ActPayments CourtArchiveRealization
open CourtAwardParagraphs Damages
open ReturnCapacity (sum distinct)
open Surety (Moment)
variable {K P I T A : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

variable (resolve : A → I) (a : Case K P I T) (ws : List (Wire K P A))
  (atTime : I → T) (unit : K) (ids : List I) (unique : distinct ids)

theorem bound (ok : check resolve a ws = true) :
    sum (fun p => sum (fun i => counted resolve a atTime unit i p) ids) (parts ws) ≤
    sum (ceiling unit) ws := by
  have append {X : Type} (f : X → Nat) (xs ys : List X) :
      sum f (xs ++ ys) = sum f xs + sum f ys := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih => change f x + sum f (xs ++ ys) = (f x + sum f xs) + sum f ys; rw [ih,Nat.add_assoc]
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [show parts (w :: ws) = w.parts ++ parts ws from rfl,append,sum]
    exact Nat.add_le_add (single _ _ _ _ ids unique w ok.1.1.2 ok.1.2) (ih ok.2)

def inUnit (f : I → Nat) (i : I) := if (a.history.src i).file.market.currency = unit then f i else 0

theorem budget (ok : check resolve a (wires a ws) = true) :
    sum (inUnit a unit (fun i => funded resolve a ws i (atTime i))) ids ≤
      sum (ceiling unit) (wires a ws) := by
  have h := bound resolve a _ atTime unit ids unique ok
  rw [← exchange ids _ (counted resolve a atTime unit)] at h
  refine Nat.le_trans (ReturnCapacity.sum_le _ _ _ ?_) h
  intro i _
  unfold inUnit counted
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

def spent (out : Answers K I T) (i : I) := cash ((out i).2 (atTime i))

def conserved (out : Answers K I T) :=
  (∀ i t v, (out i).2 t = some v → v.cash = funded resolve a ws i t) ∧
  ∀ dates currency cases, distinct cases →
    sum (inUnit a currency (spent dates out)) cases ≤
    sum (inUnit a currency (fun i => funded resolve a ws i (dates i))) cases ∧
    sum (inUnit a currency (fun i => funded resolve a ws i (dates i))) cases ≤
      sum (ceiling currency) (wires a ws)

theorem conserve (ok : sound resolve a ws) (out : Answers K I T)
    (w : Witness (ActPaymentModel.model K P I T) a out) : conserved resolve a ws out := by
  have all := fun i t => actual resolve a ws i t (ok.2.2.1 i t) out w
  refine ⟨all,?_⟩
  intro times currency cases distinctCases
  refine ⟨ReturnCapacity.sum_le _ _ _ ?_,budget _ _ _ _ _ _ distinctCases ok.2.1⟩
  intro i _
  unfold inUnit spent
  split
  · cases e : (out i).2 (times i) with
    | none => exact Nat.zero_le _
    | some v => exact Nat.le_of_eq (all _ _ v e)
  · exact Nat.le_refl _

end Obligations.Audit.ActFunding
