import Audit.BookIntakeDaily
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Damages Damages.DefaultInterest
local instance (l : Limit) : Decidable (l = .full) := by
  cases l
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  exact isFalse (by intro h; cases h)

def interest (h : DefaultInterestConsistency.History Id Party) (cut known : Moment) :=
  let a := h.account
  let f := h.file
  decide (f.ref = a.ref ∧ a.currency = f.market.currency ∧ known.before cut = false ∧
    f.completeThrough.before cut = false ∧ (a.accrued cut known).toOption = some h.accrual ∧
    cut.before a.ref.occurred = false ∧ (a.incident.breachOn a.ref.occurred.day).getD 0 ≠ 0 ∧
    f.penalty.isNone = true ∧ (a.responsible cut.day known).toOption = some true ∧
    f.limit = .full ∧ f.limitTerms.isNone = true ∧
    (f.entries cut known (fun c => c matches .restored _)).toOption = some h.restored ∧
    (f.entries cut known (· == .paidInterest395)).toOption = some h.interestRows ∧
    (f.entries cut known (· == .paidDamages)).toOption = some h.damageRows ∧
    (f.assessLoss h.restored cut known).toOption = some h.loss)

theorem interest_exact (a : Assessment (DefaultInterestConsistency.History Id Party) Unit) :
    interest a.history a.cut a.knownThrough = true ↔ (DefaultInterestConsistency.model Id Party).admissible a := by
  simp only [interest,decide_eq_true_iff,Option.isNone_iff_eq_none,ok_option]
  exact Iff.rfl

variable (q : BookSanctions.Case Id Party)
open BookSanctions

def awardTest := q.terms.record.isNone || ((hearing q).readFiled (BookSanctions.file q)).toOption.isSome

theorem award_exact : awardTest q = true ↔ awardOK q := by
  rw [awardTest,Bool.or_eq_true,Option.isNone_iff_eq_none,awardOK]
  cases (hearing q).readFiled (BookSanctions.file q) <;> simp [Except.toOption]

def courtTest :=
  interest q.interest.history q.interest.cut q.interest.knownThrough &&
  awardTest q &&
  decide ((CourtAwardEvidence.checkFacts (hearing q) (tariff q)).toOption = some () ∧
    ((hearing q).checkTariff (tariff q) (BookSanctions.file q)).toOption = some () ∧
    q.terms.relation.ref = (BookSanctions.file q).ref ∧ q.terms.relation.mode = .together ∧
    q.terms.relation.applies.atTime q.interest.knownThrough = some true ∧
    ((BookSanctions.account q).price (BookSanctions.file q) {} q.interest.cut q.interest.knownThrough).toOption =
      some (price q) ∧
    ((BookSanctions.file q).entries q.interest.cut q.interest.knownThrough (· == .paidPenalty)).toOption = some q.terms.payments)

theorem court_exact : courtTest q = true ↔ BookSanctions.valid q := by
  simp only [courtTest,Bool.and_eq_true,interest_exact,award_exact,decide_eq_true_iff,ok_option,
    BookSanctions.valid,and_assoc]
  constructor <;> rintro ⟨a,b,c,d,e⟩
  · exact ⟨a,c,d,b,e⟩
  exact ⟨a,d,b,c,e⟩

end Obligations.Audit.BookFill.Intake
