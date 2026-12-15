import Audit.BookTermsAuthority
import Obligations.LeaseChange
namespace Obligations.Audit.BookTerms
open Consistency Composition

open UnilateralExercise LeaseChange

structure Market where
  initial : Nat
  current : Nat
  positive : 0 < initial

/-- С. 45. Собственная числовая формализация границы роста ставки.
Сравнение отношений без округления промежуточных результатов. -/
def withinGrowth (base next : Nat) (m : Market) :=
  next * m.initial ≤ base * m.current

def ceiling (base : Nat) (m : Market) := base * m.current / m.initial

theorem ceiling_exact (base next : Nat) (m : Market) :
    next ≤ ceiling base m ↔ withinGrowth base next m :=
  Nat.le_div_iff_mul_le m.positive

inductive AssessmentOfRent where
  | unchanged (rent : Nat)
  | supported (rent : Nat)
  | excess (requested : Nat)
  | outsideExample
  | evidenceMissing
  deriving DecidableEq

variable {P : Type} (l : Lease P) (n : Notice l.agreement) (day : Nat)

/-- Проверка повышения при оговорке о праве арендодателя. Превышение
не заменяем автоматически какой-либо иной суммой. -/
def reviewProposal (ask : Nat) (m : Option Market) : AssessmentOfRent :=
  if l.agreement.inEffect n day then
    match m with
    | none => .evidenceMissing
    | some x => if ask ≤ ceiling l.initialRent x then .supported ask else .excess ask
  else .unchanged l.initialRent

theorem increase_exact (ask : Nat) (m : Option Market) :
    reviewProposal l n day ask m = .supported ask ↔
      UnilateralConsistency.effectiveFacts ⟨l.agreement,n⟩ day ∧
        ∃ x, m = some x ∧ withinGrowth l.initialRent ask x := by
  rw [← UnilateralConsistency.effect_iff]
  cases m <;> cases e : l.agreement.inEffect n day <;>
    simp [reviewProposal,e,ceiling_exact]

def reviewIncrease (m : Option Market) : AssessmentOfRent :=
  match n.act with
  | .terminate => .outsideExample
  | .setRent ask =>
    if l.initialRent < ask ∧ l.agreement.business = .both ∧
        l.agreement.origin n.act = some .contract
    then reviewProposal l n day ask m else .outsideExample

theorem rent_exact (ask : Nat) (m : Option Market) (change : n.act = .setRent ask) :
    reviewIncrease l n day m = .supported ask ↔
      l.initialRent < ask ∧ l.agreement.business = .both ∧
      l.agreement.origin n.act = some .contract ∧
      UnilateralConsistency.effectiveFacts ⟨l.agreement,n⟩ day ∧
      ∃ x, m = some x ∧ withinGrowth l.initialRent ask x := by
  simp only [reviewIncrease,change]
  split <;> simp_all [increase_exact,and_assoc]

theorem supported_rate (ask : Nat) (m : Option Market) (change : n.act = .setRent ask)
    (yes : reviewIncrease l n day m = .supported ask) :
    l.rateAt n day = some ask := by
  have on : l.agreement.inEffect n day = true :=
    (UnilateralConsistency.effect_iff ⟨l.agreement,n⟩ day).mpr ((rent_exact _ _ _ _ _ change).mp yes).2.2.2.1
  simp [Lease.rateAt,on,change]

theorem different_questions (ask : Nat) (m : Market) (period : Period) (cut : Nat)
    (change : n.act = .setRent ask) (on : l.agreement.inEffect n period.firstDay = true)
    (both : l.agreement.business = .both) (contract : l.agreement.origin n.act = some .contract)
    (raise : l.initialRent < ask) (excess : ceiling l.initialRent m < ask)
    (above : m.current < ask) (due : period.payableOn ≤ cut) :
    reviewIncrease l n period.firstDay (some m) = .excess ask ∧
    l.rateAt n period.firstDay = some ask ∧
    l.collectible n period cut (some ⟨m.current,true,true⟩) = m.current := by
  exact ⟨by rw [change] at contract; simp [reviewIncrease,reviewProposal,change,raise,both,contract,on,Nat.not_le_of_lt excess],
    provenExcessLimitsCollection l n period cut ask m.current change on contract raise above due⟩

end Obligations.Audit.BookTerms
