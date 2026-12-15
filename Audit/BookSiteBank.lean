import Audit.BookSiteReading
namespace Obligations.Audit.BookSite
open Consistency Composition

open BankPayment WireConsistency WireBook PaymentAllocation PaymentComponents DesignatedPayment
variable {K P I B L : Type} {s : Sales K P I} [DecidableEq B]

/-- Отделение банка не идентифицирует счёт. -/
structure Destination (B L K : Type) where
  bank : B
  office : L
  account : K
  deriving DecidableEq

variable [DecidableEq K] [DecidableEq L]
variable (m : Move (Destination B L K)) (day : Nat) (sent : Destination B L K)

def current := sent = m.change.placeOn day
instance : Decidable (current m day sent) := by unfold current; infer_instance

def guardedDay (w : Wire B L) (r : Reading) : Option (Option (Option Nat)) :=
  if current m day sent ∧ sent.bank = w.creditorBank ∧ sent.office = w.creditorOffice then
    some (legalDay w r)
  else none

theorem old_blocked (w : Wire B L) (r : Reading) (on : m.change.effectiveDay ≤ day) :
    guardedDay m day m.old w r = none := by
  simp [guardedDay,current,PlaceOfPerformance.Change.placeOn,on,Ne.symm m.change.different]

theorem account_gap (on : m.change.effectiveDay ≤ day)
    (office : m.old.office = m.change.destination.office) :
    m.old.office = (m.change.placeOn day).office ∧ ¬ current m day m.old := by
  simp [current,PlaceOfPerformance.Change.placeOn,on,office,Ne.symm m.change.different]

theorem bank_gap (w : Wire B L) :
    guardedDay m day sent w .sarbash = some none ↔
      current m day sent ∧ sent.bank = w.creditorBank ∧ sent.office = w.creditorOffice ∧
        w.payerBank = w.creditorBank := by
  by_cases same : w.payerBank = w.creditorBank <;>
    simp [guardedDay,legalDay,same,and_assoc]

/-- Узкий пример с. 73. Закрытие прежнего счёта, зависимость перемены
от кредитора и связь потери с переводом уже установлены на входе. -/
def riskCase (unaware closed failed notReturned : Bool) :=
  if m.change.causedBy = .creditor ∧ m.change.effectiveDay ≤ day ∧ sent = m.old ∧
      unaware ∧ closed ∧ failed ∧ notReturned then some PerformanceCosts.Role.creditor else none

theorem old_bank (w : Wire B L) (r : Reading)
    (caused : m.change.causedBy = .creditor) (on : m.change.effectiveDay ≤ day) :
    riskCase m day m.old true true true true = some .creditor ∧
    guardedDay m day m.old w r = none := by
  exact ⟨by simp [riskCase,on,caused],old_blocked m day w r on⟩

end Obligations.Audit.BookSite
