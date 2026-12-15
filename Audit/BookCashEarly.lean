import Audit.BookCashJoint
import Audit.EarlyPerformanceConsistency

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open TimingOfSale EarlyPerformanceConsistency

/-- Отдельная гипотеза о единственном полном и в остальном надлежащем
предложении по второму договору. Отказ не создаёт поступления. -/
structure Refusal where
  day : Nat
  policy : EarlyPolicy
  noAdverse : Bool

variable (u : Refusal)
def offer : EarlyPerformanceConsistency.History :=
  ⟨BookPayments.period (BookPayments.calendarCase g.contract (principal g.wires.opening.debt))
    g.contract.second,u.policy,g.contract.second.date,Nat.le_succ _,u.day,false,u.noAdverse⟩

def hearing : Assessment EarlyPerformanceConsistency.History Unit :=
  ⟨offer g u,g.horizon.cut,g.horizon.known,()⟩

def isolated :=
  g.contract.second.date ≤ u.day ∧ u.day < (offer g u).period.first ∧
  u.day ≤ g.horizon.cut.day ∧ p.tender.contract = .first ∧
  (BookWires.collect g.wires g.horizon.cut.day g.wires.rows).all
    (fun x => decide (x.side = .first)) = true ∧
  0 < ((days g.horizon.cut.day).debts .second).principal

def refusalLaw (o : EarlyPerformanceConsistency.Outcome) :=
  Witness early (hearing g u) o ∧
  (o.stillDue = true ↔ s.second.dueDay ≤ g.horizon.cut.day ∧
     0 < ((days g.horizon.cut.day).debts .second).principal) ∧
  (o.reviewRefusal = true ↔ early.gap (hearing g u) .breachOfGoodFaith)

theorem refusal (valid : inputs g p a z days) (scope : isolated g p days u) :
    ∃ o, refusalLaw g days u o := by
  obtain ⟨formed,_,seen,_,_,positive⟩ := scope
  have cond : conditions g days := valid.2.2.2.2.2.2.2.2
  obtain ⟨o,w⟩ := early_realizable (hearing g u) ⟨cond.2.1.2.1,formed,seen⟩
  have due : s.second.dueDay = (offer g u).period.last := cond.1.1.2.1 .second
  have repeatEq : (decide ((offer g u).period.last ≤ g.horizon.cut.day) && !false) = o.stillDue :=
    w.2 () .repeatedDemand (.answer _) rfl
  have reviewEq : review (offer g u) = o.reviewRefusal := w.2 () .reviewRefusal (.answer _) rfl
  refine ⟨o,w,?_,?_⟩
  · rw [← repeatEq,due]
    simp [positive]
  · rw [← reviewEq]
    rfl

theorem with_refusal (valid : inputs g p a z days) (scope : isolated g p days u)
    (choice : Option Nat) :
    (∃ x o, Witness (BookCash.model g p a z days) (date g) x ∧
      refusalLaw g days u o ∧ x.1.sanctions.choice = choice) ↔
      BookSanctions.allowed (docket g days) choice := by
  rw [← BookCash.extend g p a z days valid]
  obtain ⟨o,h⟩ := refusal g p a z days u valid scope
  exact ⟨fun ⟨x,_,v,_,e⟩ => ⟨x,v,e⟩,fun ⟨x,v,e⟩ => ⟨x,o,v,h,e⟩⟩

end Obligations.Audit.BookCash
