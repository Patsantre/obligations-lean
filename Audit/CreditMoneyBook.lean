import Audit.CreditOperationReview
import Audit.CreditMoney

namespace Obligations.Audit.CreditMoneyBook
open CreditMoney CreditOperationBalance CreditOperationReview PaymentCreditParts
open Discharge Surety BatchCounterBands CoverageMultiplicity ConfirmedCoverage
open PaymentDischargeConsistency Consistency

variable {P : Type} [DecidableEq P]
variable (b : Book String P) (k : Target String P) (t : Moment) (vs : List (Posting P))

def capacity (c : Delay.Case String P) (atTime : Moment) :=
  c.schedule.units - net c.schedule.units (rest c atTime atTime)

def selected (c : Delay.Case String P) (atTime : Moment) :=
  BookGrowth.added c.schedule.units (rest c atTime atTime) (closed c atTime atTime)

theorem splitPrior (d : Duty String P) (c : Delay.Case String P) (rows : List Delay.Entry)
    (n : Nat) (found : b.findDuty k = .ok d) (hist : b.history k t t = .ok c)
    (scopeOk : inScope t d = true)
    (credits : b.performanceCredits k .whole t t = .ok rows)
    (rem : b.remaining k t t = .ok n) :
    n + PaymentCreditTotal.total t rows = capacity c t ∧
    PaymentCreditTotal.total t rows = selected c t := by
  obtain ⟨plain,start⟩ := (scope t d).mp scopeOk
  have clock : t.before t = false := by simp [Moment.before]
  have size := BatchCounterDelta.size k d t t b c n clock plain ⟨found,hist,rem⟩
  have same : c.schedule.units = d.case.schedule.units := by
    rw [(b.history_preserves_facts k d t t c found hist).2]
  rw [← same] at size
  have credit := PaymentCreditRead.read c t t b k d rows found hist plain clock start credits
  rw [(PaymentCreditTotal.observed c t t b k d rows found hist plain clock credits t).2]
  have count := BookGrowth.count c.schedule.units (rest c t t) (closed c t t)
    (fun p m => (partitioned c t t p).mpr (.inl m))
  have delta := JournalDelta.difference c.schedule.units (rest c t t) (closed c t t) (paid c t t)
  obtain ⟨outside,_,missing⟩ := BatchCounterExact.corrections c.schedule.units _ _ _
    (partitioned c t t)
  unfold capacity selected
  omega

theorem prior (d : Duty String P) (c : Delay.Case String P) (rows : List Delay.Entry)
    (n : Nat) (found : b.findDuty k = .ok d) (hist : b.history k t t = .ok c)
    (scopeOk : inScope t d = true)
    (credits : b.performanceCredits k .whole t t = .ok rows)
    (rem : b.remaining k t t = .ok n) :
    n + PaymentCreditTotal.total t rows = capacity c t := by
  exact (splitPrior b k t d c rows n found hist scopeOk credits rem).1

def agrees (c : Delay.Case String P) (r : Breakdown) (n unused other : Nat) :=
  Composition.Witness combined (assessment t (capacity c t) r.recorded other)
    (result r.credited n unused other)

theorem observed (cert : certified b k t vs) (c : Delay.Case String P) (r : Breakdown)
    (n unused : Nat) (hist : b.history k t t = .ok c)
    (report : assess b k t vs = .ok r) (rem : b.remaining k t t = .ok n)
    (checked : review b k t vs = .ok (some unused)) :
    n + r.credited = capacity c t ∧ r.credited = selected c t ∧
      r.credited + unused = r.recorded := by
  obtain ⟨s,ok,_,_,_,mass,_⟩ := cert unused checked
  cases Except.ok.inj (report.symm.trans ok)
  suffices both : n + r.credited = capacity c t ∧ r.credited = selected c t from
    ⟨both.1,both.2,mass⟩
  unfold review at checked
  obtain ⟨d,found,next⟩ := (LedgerInsert.seq ..).mp checked
  have scopeOk : inScope t d = true := by
    cases h : inScope t d
    · simp [h,pure,Except.pure] at next
    rfl
  unfold assess at report
  obtain ⟨e,find,h⟩ := (LedgerInsert.seq ..).mp report
  obtain ⟨a,read,y⟩ := (LedgerInsert.seq ..).mp h
  obtain ⟨rows,credits,out⟩ := (LedgerInsert.seq ..).mp y
  cases Except.ok.inj (found.symm.trans find)
  cases Except.ok.inj (hist.symm.trans read)
  have eq : amounts b k t vs d c rows = r := Except.ok.inj out
  rw [← eq]
  exact splitPrior b k t d c rows n found hist scopeOk credits rem

theorem compare (cert : certified b k t vs) (c : Delay.Case String P) (r : Breakdown)
    (n unused other : Nat) (hist : b.history k t t = .ok c)
    (report : assess b k t vs = .ok r) (rem : b.remaining k t t = .ok n)
    (checked : review b k t vs = .ok (some unused)) :
    agrees t c r n unused other ↔ n = 0 ∨ unused = 0 := by
  obtain ⟨cap,_,mass⟩ := observed b k t vs cert c r n unused hist report rem checked
  exact common_iff _ _ _ _ _ _ _ cap mass

end Obligations.Audit.CreditMoneyBook
