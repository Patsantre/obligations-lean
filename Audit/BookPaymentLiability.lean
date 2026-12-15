import Audit.BookPaymentInterest

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)
open CalendarPaymentInterest CalendarPaymentSanctions
variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (key : Side → Discharge.Target K P) (episode : K) (different : distinct key)

structure Interest (K P : Type) where
  side : Side
  currency : K
  district : K
  rates : Damages.DefaultInterest.Rates K
  liability : Nat → Penalty.Liability
  file : Damages.File K P
  accrual : Damages.DefaultInterest.Accrued
  loss : Damages.Loss
  restored : List (Damages.Receipt K P)
  interestRows : List (Damages.Receipt K P)
  damageRows : List (Damages.Receipt K P)

variable (d : Interest K P) (r : Profile)

def facts : DefaultInterestConsistency.History K P :=
  ⟨account c h start b rs key episode d.side d.currency d.district d.rates d.liability,
    d.file,d.accrual,d.loss,d.restored,d.interestRows,d.damageRows⟩

def assessInterest : Assessment (DefaultInterestConsistency.History K P) Unit :=
  ⟨facts c h start b rs key episode d,h.cut,h.known,()⟩

theorem registered : Specializes (DefaultInterestConsistency.model K P)
    (entry ⟨.liability,3⟩).statement := by
  exact .typeArg K (.typeArg P (.arg (inferInstance : DecidableEq K) (.arg (inferInstance : DecidableEq P) .direct)))

def jointModel :=
  let f := facts c h start b rs key episode d
  let m := Composition.model (review rs r) (DefaultInterestConsistency.model K P)
    Projection.identity (⟨fun _ => f,fun _ => ()⟩ : Projection Unit Profile _ Unit)
    (fun _ x y =>
      (∀ day, f.account.incident.breachOn (day+1) = baseAt c start b rs x.1 d.side day ∧
        dailyBase (calendarCase c b) d.side start.day (visible h xs) (day+1) =
          .ok (baseAt c start b rs x.1 d.side day)) ∧
      f.account.claims f.file h.cut h.known = .ok y)
  {m with admissible := fun a => a = assess (date h) r ∧ m.admissible a}

theorem joint : JointlyRealizable (jointModel c h start b xs rs key episode d r) := by
  rintro a ⟨e,hl,hr⟩
  subst a
  obtain ⟨⟨o,locals⟩,w⟩ := (works (rows rs) r).2 _ hl
  obtain ⟨y,v⟩ := DefaultInterestConsistency.interest_realizable
    (assessInterest c h start b rs key episode d) hr
  refine ⟨((o,locals),y),?_⟩
  unfold jointModel
  dsimp only
  apply (Composition.witness_iff ..).mpr
  refine ⟨w,v,?_,v.2 () () (.report _) rfl⟩
  intro day
  exact ⟨base c h start b xs rs ok key episode d.side d.currency d.district d.rates d.liability
    r o locals w day,computed c h start b xs rs ok key episode different d.side
    d.currency d.district d.rates d.liability r o locals w day⟩

end Obligations.Audit.BookPayments
