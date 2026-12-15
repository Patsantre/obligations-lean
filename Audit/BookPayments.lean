import Audit.BookFullScope

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)

structure File where
  payment : Case
  cut : Moment
  known : Moment
  basis : Side → PartialPerformance.EnrichmentCase

def period (c : Case) (p : Period) : Window :=
  ⟨p.date + 1,c.calendar.lastDay (p.date + p.count),
    Nat.le_trans (Nat.add_le_add_left p.positive _) (c.calendar.firstOpenAtOrAfter _).1⟩

theorem correct (c : Case) (p : Period) :
    c.calendar.validDaysAfterDate p.date p.count (period c p) :=
  ⟨rfl,c.calendar.firstOpenAtOrAfter _⟩

variable (f : File)

def order :=
  let c := f.payment
  datedOrder (period c c.first).last (period c c.second).last
    c.firstSecurity c.secondSecurity f.cut.day c.direction

def received : Assessment PaymentConsistency.History Unit :=
  ⟨⟨f.payment.balances,f.payment.paid,order f⟩,f.cut,f.known,()⟩

def net := forDistribution (received f)

def dated : Assessment Case Unit :=
  ⟨{f.payment with paid := (net f).history.paid},f.cut,f.known,()⟩

def valid := settlement.admissible (received f)

theorem dated_ok (h : valid f) : datedPayment.admissible (dated f) := by
  refine ⟨h.1,?_⟩
  intro a b ha hb
  have one := daysAfterDate_compatible _ _ _ a _ ha (correct f.payment f.payment.first)
  have two := daysAfterDate_compatible _ _ _ b _ hb (correct f.payment f.payment.second)
  subst a b
  exact h.2

theorem schedule (x : Amounts) :
    Witness datedPayment (dated f) x ↔ Witness distribution (net f) x := by
  constructor
  · rintro ⟨⟨a,b,ha,hb,p⟩,h⟩
    have one := daysAfterDate_compatible _ _ _ a _ ha (correct f.payment f.payment.first)
    have two := daysAfterDate_compatible _ _ _ b _ hb (correct f.payment f.payment.second)
    subst a b
    exact ⟨p,fun n c v d => h n c v ⟨_,_,correct _ _,correct _ _,d⟩⟩
  · rintro ⟨p,h⟩
    refine ⟨⟨_,_,correct f.payment f.payment.first,correct f.payment f.payment.second,p⟩,?_⟩
    rintro n c v ⟨a,b,ha,hb,d⟩
    have one := daysAfterDate_compatible _ _ _ a _ ha (correct f.payment f.payment.first)
    have two := daysAfterDate_compatible _ _ _ b _ hb (correct f.payment f.payment.second)
    subst a b
    exact h n c v d

def post := (order f).credit f.payment.balances f.payment.paid

abbrev Payment := Distribution f.payment.balances f.payment.paid

theorem exists_payment (h : valid f) : ∃ d : Payment f, post f = .ok d := by
  obtain ⟨d,e,_⟩ := credit_exists _ _ _ h.2
  exact ⟨d,e⟩

theorem posted (h : valid f) (p : Payment f) (eq : post f = .ok p) :
    Witness datedPayment (dated f) p.shares ∧ Witness distribution (net f) p.shares ∧
    Witness settlement (received f) (executed (received f).history p) ∧
    reconciled (received f) p.shares (executed (received f).history p) := by
  obtain ⟨d,s,t⟩ := (Composition.witness_iff ..).mp (posted_witness (received f) h p eq)
  exact ⟨(schedule _ _).mpr d,d,s,t⟩

end Obligations.Audit.BookPayments
