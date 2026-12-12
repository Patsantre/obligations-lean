import Obligations.Death
import Obligations.Liquidation
import Obligations.Consistency

namespace Obligations.Audit.PersonalLiquidationConsistency
open Discharge Consistency
open Surety (Moment)
open ClaimTransfer.Statutory (Evidence)

inductive Sequence where | deathFirst | liquidationFirst | simultaneous
inductive Slice where | beforeBoth | firstDate | afterBoth

private def days : Sequence → Nat × Nat
  | .deathFirst => (2,4)
  | .liquidationFirst => (4,2)
  | .simultaneous => (2,2)

private def day : Slice → Nat | .beforeBoth => 1 | .firstDate => 2 | .afterBoth => 5
private def t (n : Nat) : Moment := ⟨n,0⟩
private def key : Target String Nat := ⟨"услуга","личное предоставление",1,2⟩
private def other : Target String Nat := ⟨"поставка","цена",3,4⟩
private def duty (k : Target String Nat) (n : Nat) : Duty String Nat :=
  ⟨{schedule := ⟨⟨k.contract,k.duty,"срок",k.debtor,k.creditor,t 1⟩,
    t 0,n,[⟨t 1,n⟩],[],t 6⟩},true⟩
private def book : Book String Nat := {duties := [duty key 3,duty other 7]}
private def yes := Evidence.decided true (t 0)

private def read (s : Sequence) (slice : Slice) (postDeathFirst : Bool) :
    Except (Sum (Damages.Issue String) Liquidation.Issue) (Nat × Nat) := do
  let (d,l) := days s
  let death : Death.Event Nat := ⟨"смерть",2,t d,.decided true (t d)⟩
  let registry : Liquidation.Registry Nat := ⟨1,"ликвидация",t l,.liquidation,.decided true (t l),.pending⟩
  let cut := t (day slice)
  let personal := fun b => (death.personalBook ⟨key,.creditor,yes,.pending⟩ b cut (t 6)).mapError Sum.inl
  let liquidated := fun b => (registry.ordinaryDebt key b yes cut (t 6)).mapError Sum.inr
  let result ← if postDeathFirst then do liquidated (← personal book) else do personal (← liquidated book)
  return (← (result.remaining key cut (t 6)).mapError Sum.inl,← (result.remaining other cut (t 6)).mapError Sum.inl)

private def outcome (s : Sequence) (slice : Slice) : Nat × Nat :=
  (if day slice < min (days s).1 (days s).2 then 3 else 0,7)

theorem same_remaining (s : Sequence) (slice : Slice) (postDeathFirst : Bool) :
    read s slice postDeathFirst = .ok (outcome s slice) := by
  cases s <;> cases slice <;> cases postDeathFirst <;> rfl

def model : Model Sequence Unit Bool Slice (Except (Sum (Damages.Issue String) Liquidation.Issue) (Nat × Nat))
    (Slice → Nat × Nat) where
  admissible a := a.cut = t 5 ∧ a.knownThrough = t 6
  possible a o := o = outcome a.history
  derives a order slice v := v = read a.history slice order
  satisfies o slice v := v = .ok (o slice)
  gap _ _ := False

theorem joint_termination : JointlyRealizable model := by
  intro a _
  refine ⟨_,rfl,?_⟩
  intro order slice v law
  exact law.trans (same_remaining a.history slice order)

end Obligations.Audit.PersonalLiquidationConsistency
