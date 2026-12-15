import Audit.BookPaymentLiability
import Audit.BookFunding

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]

structure Terms (K P : Type) where
  fixed : FixedTerms K P
  through : Moment
  court : PenaltyConsistency.CourtHistory
  record : Option (PenaltyAward K P)
  relation : DefaultInterest.Arrangement K P
  payments : List (Damages.Receipt K P)

structure Case (K P : Type) where
  interest : Assessment (DefaultInterestConsistency.History K P) Unit
  terms : Terms K P
  reading : Profile

variable (q : Case K P)

def account := q.interest.history.account
def file := {q.interest.history.file with penalty := q.terms.record}

def hearing : Hearing K P :=
  ⟨(account q).ref,(account q).currency,q.terms.through,
    ⟨q.terms.court,q.interest.cut,q.interest.knownThrough,minimumRule q.reading⟩⟩

def tariff : TariffFile K P :=
  let t := q.terms.fixed
  ⟨⟨(account q).incident,t.clause,t.agreed,t.statutory,t.statuteApplies,t.mayIncrease,
    t.fixedClause⟩,t.ref,t.currency⟩

def price : DefaultInterest.Priced :=
  ⟨q.interest.history.accrual,q.interest.history.accrual.amount⟩

def awardOK : Prop :=
  q.terms.record = none ∨ ∃ n, (hearing q).readFiled (file q) = .ok n

def valid : Prop :=
  (DefaultInterestConsistency.model K P).admissible q.interest ∧
  CourtAwardEvidence.checkFacts (hearing q) (tariff q) = .ok () ∧
  (hearing q).checkTariff (tariff q) (file q) = .ok () ∧ awardOK q ∧
  q.terms.relation.ref = (file q).ref ∧ q.terms.relation.mode = .together ∧
  q.terms.relation.applies.atTime q.interest.knownThrough = some true ∧
  (account q).price (file q) {} q.interest.cut q.interest.knownThrough = .ok (price q) ∧
  (file q).entries q.interest.cut q.interest.knownThrough (· == .paidPenalty) = .ok q.terms.payments

def allowed (choice : Option Nat) :=
  PenaltyConsistency.court.possible (hearing q).assessment choice ∧
  (q.terms.record = none ∨ ∃ n, (hearing q).readFiled (file q) = .ok n ∧ choice = some n)

def offset (n : Nat) : Assessment (OffsetDamagesConsistency.History K P) Unit :=
  let i := q.interest.history
  ⟨⟨file q,n,i.loss,i.restored,q.terms.payments,i.damageRows⟩,q.interest.cut,q.interest.knownThrough,()⟩

def payments : AmountsDue :=
  ⟨sumCredits q.interest.history.interestRows .paidInterest395,
    sumCredits q.terms.payments .paidPenalty,
    sumCredits q.interest.history.damageRows .paidDamages⟩

def due (n : Nat) : AmountsDue :=
  let i := q.interest.history
  ⟨i.accrual.amount,n,i.loss.net-i.accrual.amount-n⟩

def settled (n : Nat) := allocate (due q n) (payments q)

theorem total (n : Nat) :
    (settled q n).total = max (q.interest.history.accrual.amount + n) q.interest.history.loss.net -
      (payments q).total := by
  rw [settled,conservation]
  simp only [due,AmountsDue.total]
  omega

end Obligations.Audit.BookSanctions
