import Audit.FamilyComposition
import Audit.PaymentDischargeConsistency
import Obligations.PluralObligation

namespace Obligations.Audit.PaymentFamily
open Consistency PaymentConsistency PaymentDischargeConsistency PaymentAllocation PluralObligation

/-- Отдельные расчёты по непересекающимся парам долгов. За каждой парой
закреплено своё поступление, общая полученная сумма известна независимо. -/
structure Book (n : Nat) where
  accounts : Fin n → History
  received : Nat

abbrev Result (n : Nat) := Fin n → Amounts × (Account → Nat)

def projection (i : Fin n) : Projection (Book n) Unit History Unit :=
  ⟨fun b => b.accounts i,id⟩

def parts (i : Fin n) : Family.Part (Book n) Unit (Result n) :=
  Family.part combined (projection i) (fun o => o i)

def eligible (a : Assessment (Book n) Unit) : Prop :=
  sumMembers n (fun i => (a.history.accounts i).paid) = a.history.received ∧
  ∀ i, settlement.admissible (projection i a)

def balanced (a : Assessment (Book n) Unit) (o : Result n) : Prop :=
  sumMembers n (fun i => (o i).1.total) + sumMembers n (fun i => (o i).2 .unapplied) =
    a.history.received

def model (n : Nat) := Family.model (@parts n) eligible balanced

private theorem sum_parts (x y z : Fin n → Nat) (eq : ∀ i, x i + y i = z i) :
    sumMembers n x + sumMembers n y = sumMembers n z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => z i.succ) (fun i => eq i.succ)
    have head := eq 0
    simp only [sumMembers]
    omega

theorem jointly_realizable (n : Nat) : JointlyRealizable (model n) := by
  apply Family.joint_of_lift
  · intro a h i _
    exact (combined_admissible _).mpr (h.2 i)
  · intro _
    exact allocation_and_settlement_joint
  · intro a valid xs all
    let o : Result n := fun i => xs i trivial
    refine ⟨o,?_,fun _ _ => rfl⟩
    change sumMembers n _ + sumMembers n _ = _
    rw [← valid.1]
    apply sum_parts
    intro i
    have w : Composition.Witness combined (projection i a) (o i) := all i trivial
    have h := w.1.2.2.2
    exact (Nat.add_comm ..).trans h

theorem witness_unique {a : Assessment (Book n) Unit} {x y : Result n}
    (first : Composition.Witness (model n) a x) (second : Composition.Witness (model n) a y) :
    x = y := by
  obtain ⟨_,one⟩ := (Family.witness_iff ..).mp first
  obtain ⟨_,two⟩ := (Family.witness_iff ..).mp second
  exact funext (fun i => combined_outcome_unique (projection i a)
    (one i trivial).1 (two i trivial).1)

theorem received_exact (a : Assessment (Book n) Unit)
    (localOk : ∀ i, settlement.admissible (projection i a)) :
    (∃ o, Composition.Witness (model n) a o) ↔
      sumMembers n (fun i => (a.history.accounts i).paid) = a.history.received := by
  constructor
  · rintro ⟨o,w⟩
    obtain ⟨total,all⟩ := (Family.witness_iff ..).mp w
    have partsOk (i : Fin n) : Composition.Witness combined (projection i a) (o i) := all i trivial
    have sums := sum_parts (fun i => (o i).1.total) (fun i => (o i).2 .unapplied)
      (fun i => (a.history.accounts i).paid)
      (fun i => (Nat.add_comm ..).trans (partsOk i).1.2.2.2)
    exact sums.symm.trans total
  · intro total
    exact jointly_realizable n a ⟨total,localOk⟩

end Obligations.Audit.PaymentFamily
