import Obligations.DelayMoney
import Obligations.DelayRemedies
import Obligations.Consistency

namespace Obligations.Audit.MutualDelayConsistency
open Delay Damages Consistency
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)
open Subsidiary (Portion)

private def t (day : Nat) : Moment := ⟨day,0⟩
private def yes : Evidence := .decided true (t 0)
private def ref : Ref Nat Nat := ⟨0,1,2,3,4,t 1⟩
private def blockedPart (both : Bool) : Portion := ⟨0,if both then 2 else 1⟩

private def history (both : Bool) : Delay.Case Nat Nat :=
  let barrier : Barrier Nat Nat := {
    ref, id := 5, actor := ref.creditor, receivesAs := .creditor, part := blockedPart both
    starts := t 1, established := yes, ends := some (t 3,.decided true (t 3))
    ground := .refusedTender yes yes, otherwiseAble := yes, preventsPerformance := yes }
  {schedule := ⟨ref,t 0,2,[⟨t 1,2⟩],[],t 3⟩, barriers := [barrier]}

private def refuse (both : Bool) (part : Portion) (day : Nat) :=
  (history both).refusal part (t day)
    ⟨⟨0,1⟩,4,3,t day,.decided true (t day),.decided true (t day)⟩ (t day) (t 3)

private def interest (both : Bool) := (history both).useInterest 0 3 (t 3)
  (fun _ base => .ok (.whole base))

/-- Ставка одна денежная единица за единицу базы за день; выбрана для наблюдения базы. -/
theorem period_balance (both : Bool) :
    refuse both (blockedPart both) 2 = .ok false ∧
    refuse both ⟨1,2⟩ 2 = .ok (!both) ∧
    refuse both (blockedPart both) 3 = .ok true ∧
    interest both = .ok (2 * (2 - (blockedPart both).hi) + 2) := by
  cases both <;> exact ⟨rfl,rfl,rfl,rfl⟩

inductive Finding where
  | refusal (part : Portion) (day : Nat) (allowed : Bool)
  | charge (amount : Nat)

def model : Model Bool Unit Unit Unit Finding (Nat × Nat) where
  admissible a := a.cut = t 3 ∧ a.knownThrough = t 3
  possible a o := o = ((blockedPart a.history).hi,2)
  derives a _ _ f := match f with
    | .refusal part d b => ((part = blockedPart a.history ∧ (d = 2 ∨ d = 3)) ∨
        (part = ⟨1,2⟩ ∧ d = 2)) ∧ refuse a.history part d = .ok b
    | .charge n => interest a.history = .ok n
  satisfies o _ f := match f with
    | .refusal part d b => b = decide (d = 3 ∨ o.1 ≤ part.lo)
    | .charge n => n = 2 * (o.2 - o.1) + o.2
  gap _ _ := False

theorem delay_realizable : JointlyRealizable model := by
  intro a _
  refine ⟨_,rfl,?_⟩
  intro _ _ f law
  obtain ⟨blocked,last,afterEnd,amount⟩ := period_balance a.history
  cases f with
  | charge n => exact Except.ok.inj (law.symm.trans amount)
  | refusal part d b =>
    obtain ⟨scope,res⟩ := law
    rcases scope with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩
    · rw [blocked] at res
      cases res
      cases a.history <;> rfl
    · rw [afterEnd] at res
      cases res
      rfl
    · rw [last] at res
      cases res
      cases a.history <;> rfl

end Obligations.Audit.MutualDelayConsistency
