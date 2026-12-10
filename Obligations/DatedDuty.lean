import Obligations.Basic

/-! Общее представление исполнения обязанности с определённым сроком.
Дни — последовательные номера, состояние оценивается на конец дня. В этой части
модели полное исполнение однократное; длительное воздержание и частичные платежи
требуют своих правил о том, какое событие следует зачесть. -/

namespace Obligations

structure PerformanceEvent where
  day : Nat
  accepted : Bool

/-- Определённый по фактам исход. pending означает установленное отсутствие
полного исполнения на рассматриваемом горизонте. fulfilled означает юридически
зачтённое полное исполнение этой конкретной обязанности. -/
inductive PerformanceHistory where
  | pending
  | fulfilled (event : PerformanceEvent)

structure DatedDuty (Party Act : Type) where
  duty : Obligation Party Act
  dueDay : Nat
  history : PerformanceHistory

def DatedDuty.DueAndOutstanding {Party Act : Type} (d : DatedDuty Party Act) (asOf : Nat) : Prop :=
  d.dueDay ≤ asOf ∧ match d.history with
    | .pending => True
    | .fulfilled event => asOf < event.day

/-- Число полных периодов после указанной судом границы. Последняя граница —
более ранняя из двух дат: конец расчётного периода и день полного исполнения. -/
def PerformanceHistory.missedPeriods (history : PerformanceHistory) (start asOf : Nat) : Nat :=
  match history with
  | .pending => asOf - start
  | .fulfilled event => min asOf event.day - start

end Obligations
