import Audit.BookDefenceTable
import Audit.BookDefenceDecision
namespace Obligations.Audit.BookDefence
open PluralObligation
open Account (ExternalEvent)
variable {n face : Nat} {G I : Type}

inductive Issue where
  | delivery | fraud | term
  deriving DecidableEq

def belongs : Issue → Fin 3 → Prop
  | .delivery, _ => True
  | .fraud, i => i = 1
  | .term, i => i = 0 ∨ i = 2

def filing (i j : Fin 3) (g : Issue) : Hearing 3 Issue := ⟨i,10,[⟨j,g⟩]⟩

theorem single (i j : Fin 3) (g : Issue) (s : Issue → Prop) :
    opposed belongs s (filing i j g) ↔ j = i ∧ belongs g i ∧ s g := by
  have a := standing belongs s (⟨i,10,[]⟩ : Hearing 3 Issue) ⟨j,g⟩
  have b : ¬ opposed belongs s ⟨i,10,[]⟩ := by simp [opposed,invoked]
  exact a.trans (or_iff_right b)

theorem nondelivery (i : Fin 3) (s : Issue → Prop) :
    opposed belongs s (filing i i .delivery) ↔ s .delivery := by
  simp [single,belongs]

theorem fraud_other (s : Issue → Prop) :
    ¬ opposed belongs s (filing 0 0 .fraud) ∧ ¬ opposed belongs s (filing 0 1 .fraud) := by
  simp [single,belongs]

theorem clause (s : Issue → Prop) (h : s .term) :
    opposed belongs s (filing 0 0 .term) ∧ ¬ opposed belongs s (filing 1 1 .term) ∧
    opposed belongs s (filing 2 2 .term) := by
  simp [single,belongs,h]

/-- At the observation date, interruption has already been qualified for j. -/
theorem interruption (a : BookDemand.Ledger n face) (i j : Fin n) (ne : i ≠ j)
    (k : Nat) (pos : 0 < k) (bound : k ≤ a.remaining) :
    let facts := fun d : Fin n => SeveralDebtors.ClaimFacts.mk True (d = i) True
    ¬ a.passesClaimChecks facts False i k ∧ a.passesClaimChecks facts False j k := by
  simp [Account.passesClaimChecks,Account.claimAmount,SeveralDebtors.ClaimFacts.PassesTwoChecks,
    pos,bound,Ne.symm ne]

def conflict : Family Bool Unit :=
  ⟨fun _ => True,fun _ _ => True,fun i => i = true,fun i => i = false,
    fun _ => False,fun _ => False⟩

theorem incompatible : ¬ ∃ s, fits conflict s := by
  rintro ⟨s,h⟩
  exact h.2.2.2 false rfl (h.2.2.1 true rfl)

theorem alternatives (g : Bool) :
    let f : Family Unit Bool := ⟨fun _ => True,fun _ _ => True,fun _ => False,fun _ => True,
      fun _ => False,fun _ => False⟩
    ∃ s, fits f s ∧ ¬ s g := by
  intro f
  refine ⟨fun k => k ≠ g,⟨fun _ h => False.elim h,fun _ _ h => h,fun _ h => False.elim h,?_⟩,
    fun h => h rfl⟩
  exact fun _ _ h => h.2 ⟨!g,trivial,by cases g <;> decide⟩

end Obligations.Audit.BookDefence
