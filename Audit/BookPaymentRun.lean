import Audit.BookPaymentExact
import Audit.CalendarPaymentFamily
import Audit.PaymentHistoryConsistency
import Audit.CalendarPaymentHistory

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)

structure Contract where
  calendar : Calendar
  first : Period
  second : Period
  firstSecurity : Security
  secondSecurity : Security
  basis : Side → PartialPerformance.EnrichmentCase

abbrev Transfer := CalendarPaymentHistory.Event

structure Horizon where
  cut : Moment
  known : Moment

inductive Issue where
  | clock
  | outOfOrder (stamp : Moment)
  | allocation (stamp : Moment) (cause : Unresolved)

variable (c : Contract) (h : Horizon)

def input (b : Amounts) (x : Transfer) : File :=
  ⟨⟨c.calendar,c.first,c.second,c.firstSecurity,c.secondSecurity,x.direction,b,x.amount⟩,
    x.stamp,h.known,c.basis⟩

def remaining (r : Record) : Amounts :=
  ⟨r.file.payment.balances.first - r.payment.shares.first,
    r.file.payment.balances.second - r.payment.shares.second⟩

def receipt (r : Record) : Receipt := ⟨r.file.cut,order r.file,r.file.payment.paid⟩

def run : Moment → Amounts → List Transfer → Except Issue (List Record)
  | _,_,[] => .ok []
  | start,b,x::xs =>
    if h.cut.before x.stamp then run start b xs
    else if x.stamp.before start then .error (.outOfOrder x.stamp)
    else
      match e : post (input c h b x) with
      | .error err => .error (.allocation x.stamp err)
      | .ok p =>
        let r := Record.mk (input c h b x) p e
        (run x.stamp (remaining r) xs).map (r :: ·)

def compile (start : Moment) (b : Amounts) (xs : List Transfer) :=
  if h.known.before h.cut || h.cut.before start then Except.error Issue.clock
  else run c h start b xs

def Linked : Moment → Amounts → List Record → Prop
  | _,_,[] => True
  | start,b,r::rs => r.file.cut.before start = false ∧ h.cut.before r.file.cut = false ∧
    r.file.known = h.known ∧ r.file.payment.balances = b ∧ Linked r.file.cut (remaining r) rs

def visible (xs : List Transfer) := xs.filter fun x => !h.cut.before x.stamp

def event (x : Transfer) : Receipt :=
  ⟨x.stamp,order (input c h ⟨0,0⟩ x),x.amount⟩

theorem linked (xs : List Transfer) (start : Moment) (b : Amounts) (rs : List Record)
    (ok : run c h start b xs = .ok rs) :
    Linked h start b rs ∧ rs.map receipt = (visible h xs).map (event c h) := by
  induction xs generalizing start b rs with
  | nil => cases ok; exact ⟨trivial,rfl⟩
  | cons x xs ih =>
    rw [run] at ok
    cases future : h.cut.before x.stamp with
    | true =>
      simp only [future,if_true] at ok
      simpa [visible,List.filter,future] using ih _ _ _ ok
    | false =>
      cases past : x.stamp.before start with
      | true => simp [future,past] at ok
      | false =>
        simp only [future,past,Bool.false_eq_true,if_false] at ok
        split at ok
        · contradiction
        · rename_i p e
          let r := Record.mk (input c h b x) p e
          change (run c h x.stamp (remaining r) xs).map (r :: ·) = .ok rs at ok
          cases z : run c h x.stamp (remaining r) xs with
          | error => rw [z] at ok; contradiction
          | ok tail =>
            rw [z] at ok
            cases ok
            obtain ⟨l,m⟩ := ih _ _ _ z
            refine ⟨⟨past,future,rfl,rfl,l⟩,?_⟩
            simp only [visible,List.filter,future,Bool.not_false,List.map_cons] at m ⊢
            rw [m]
            rfl

end Obligations.Audit.BookPayments
