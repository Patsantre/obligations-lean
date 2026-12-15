import Audit.BookPaymentCertificate
import Audit.CalendarPaymentSanctions

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)
open CalendarPaymentInterest CalendarPaymentSanctions
variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (key : Side → Discharge.Target K P) (episode : K) (different : distinct key)

def calendarCase : Case :=
  ⟨c.calendar,c.first,c.second,c.firstSecurity,c.secondSecurity,.absent,b,0⟩

theorem filtered :
    CalendarPaymentHistory.visible h.cut (visible h xs) = visible h xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : h.cut.before x.stamp <;>
      simp [CalendarPaymentHistory.visible,visible,List.filter,e] at ih ⊢ <;> exact ih

theorem chronology (ys : List Transfer)
    (ord : PaymentHistoryConsistency.orderedFrom start (ys.map (event c h))) :
    (∀ y ∈ ys, start.day ≤ y.stamp.day) ∧ chronological ys := by
  induction ys generalizing start with
  | nil => exact ⟨by simp,trivial⟩
  | cons x xs ih =>
    have le : x.stamp.before start = false := ord.1
    have d : start.day ≤ x.stamp.day := by simp [Moment.before] at le; omega
    obtain ⟨p,q⟩ := ih x.stamp ord.2
    refine ⟨?_,p,q⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|m
    · exact d
    · exact Nat.le_trans d (p _ m)

variable (ok : compile c h start b xs = .ok rs)

theorem chronological_run : chronological (visible h xs) := by
  obtain ⟨_,_,l,e⟩ := checked _ _ _ _ _ _ ok
  have ord := ordered _ _ _ _ l
  rw [e] at ord
  exact (chronology c h start _ ord).2

theorem same_book :
    CalendarPaymentHistory.Trace (calendarCase c b) (initial b) (visible h xs) (finish (initial b) rs) := by
  have adm := (admissible_iff _ _ _ _ _ key episode different).mpr ⟨rs,ok⟩
  have eq := CalendarPaymentHistory.history_exact (journal c h start b xs key episode)
    (calendarCase c b) (visible h xs) rfl adm (finish (initial b) rs)
  have tr := eq.mpr (history _ _ _ _ _ _ ok key episode different)
  rw [← filtered h xs]
  exact tr

end Obligations.Audit.BookPayments
