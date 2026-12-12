import Audit.DesignatedTransferParagraphs

namespace Obligations.Audit.PaymentPriorityReadings
open PaymentComponents PerformanceCostConsistency Consistency

/-- Предметная реконструкция к гл. 2 § 14. Сравнение очередностей
условно: действительность соглашения устанавливается в самом деле. -/
def otherDue (d : Debt) : OrdinaryPart → Nat
  | .costs => d.useInterest + d.principal
  | .useInterest => d.principal + d.costs
  | .principal => d.costs + d.useInterest

private def firstOrder : OrdinaryPart → Priority
  | .costs => statutory
  | .useInterest => ⟨.useInterest,.principal,.costs,by decide⟩
  | .principal => ⟨.principal,.costs,.useInterest,by decide⟩

private def lastOrder : OrdinaryPart → Priority
  | .costs => firstOrder .useInterest
  | .useInterest => firstOrder .principal
  | .principal => statutory

private theorem earlier_bound (d : Debt) (o : Priority) (c : OrdinaryPart) :
    earlier d o c ≤ otherDue d c := by
  obtain ⟨a,b,e,hab,hbe,hae⟩ := o
  cases a <;> cases b <;> cases e <;> try contradiction
  all_goals cases c <;> simp [earlier,otherDue,Debt.amount] <;> omega

theorem component_independent (d : Debt) (paid : Nat) (c : OrdinaryPart) :
    (∀ i j : Priority, (d.settle paid i).remaining.amount c = (d.settle paid j).remaining.amount c) ↔
      paid = 0 ∨ d.amount c = 0 ∨ otherDue d c = 0 ∨ d.amount c + otherDue d c ≤ paid := by
  simp only [component_balance]
  constructor
  · intro all
    have eq := all (firstOrder c) (lastOrder c)
    have lo : earlier d (firstOrder c) c = 0 := by cases c <;> rfl
    have hi : earlier d (lastOrder c) c = otherDue d c := by cases c <;> rfl
    rw [lo,hi] at eq
    omega
  · intro h i j
    have := earlier_bound d i c
    have := earlier_bound d j c
    rcases h with h | h | h | h <;> omega

/-- Один остаток по каждому компоненту задаёт единую ведомость.
Проценты за просрочку и излишек уже однозначны при всех очередностях. -/
theorem settlement_independent (d : Debt) (paid : Nat) :
    (∀ i j : Priority, d.settle paid i = d.settle paid j) ↔
      ∀ c, paid = 0 ∨ d.amount c = 0 ∨ otherDue d c = 0 ∨ d.amount c + otherDue d c ≤ paid := by
  constructor
  · intro h c
    exact (component_independent ..).mp (fun i j => by rw [h i j])
  · intro h i j
    have same := fun c => (component_independent ..).mpr (h c) i j
    have x := same .costs
    have y := same .useInterest
    have z := same .principal
    have u := (lastInLine d paid i).1.trans (lastInLine d paid j).1.symm
    have v := (lastInLine d paid i).2.trans (lastInLine d paid j).2.symm
    cases hi : d.settle paid i with
    | mk l a =>
      cases hj : d.settle paid j with
      | mk r b => rw [hi,hj] at x y z u v; cases l; cases r; simp_all [Debt.amount]

open DesignatedTransferParagraphs

def withOrder (a : Assessment DesignatedTransferParagraphs.History Unit) (i : Priority) :=
  {a with history := {a.history with order := i}}

/-- Тот же критерий для общего исхода по четырём параграфам:
расходы, очередность компонентов, назначение платежа и прекращение долга. -/
theorem common_witness (a : Assessment DesignatedTransferParagraphs.History Unit) (ok : valid a) :
    (∃ o, ∀ i, Composition.Witness model (withOrder a i) o) ↔
      ∀ c, a.history.transfer.receivedBySeller = 0 ∨ a.history.debt.amount c = 0 ∨
        otherDue a.history.debt c = 0 ∨
        a.history.debt.amount c + otherDue a.history.debt c ≤ a.history.transfer.receivedBySeller := by
  rw [← settlement_independent]
  constructor
  · rintro ⟨o,w⟩ i j
    have eq := ((outcome_exact (withOrder a i) ok o).mp (w i)).symm.trans
      ((outcome_exact (withOrder a j) ok o).mp (w j))
    exact congrArg (fun (t : DesignatedTransferParagraphs.Outcome) => t.transfer.result) eq
  · intro same
    refine ⟨statement (withOrder a statutory).history,fun i => (outcome_exact (withOrder a i) ok _).mpr ?_⟩
    simp only [statement,withOrder]
    rw [same statutory i]

example : ¬ ∀ i j : Priority, (Debt.mk 5 10 85 0).settle 12 i = (Debt.mk 5 10 85 0).settle 12 j := by
  intro all
  have := (settlement_independent ..).mp all .principal
  exact (by decide : ¬ (12 = 0 ∨ (Debt.mk 5 10 85 0).amount .principal = 0 ∨
    otherDue ⟨5,10,85,0⟩ .principal = 0 ∨ (Debt.mk 5 10 85 0).amount .principal +
      otherDue ⟨5,10,85,0⟩ .principal ≤ 12)) this
example : ∀ i j : Priority, (Debt.mk 5 10 85 7).settle 101 i = (Debt.mk 5 10 85 7).settle 101 j := by
  apply (settlement_independent ..).mpr
  intro c
  cases c <;> decide

end Obligations.Audit.PaymentPriorityReadings
