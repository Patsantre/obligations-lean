import Audit.BookPaymentComplete

namespace Obligations.Audit.BookPayments
open Consistency Composition PaymentAllocation PaymentConsistency PaymentDischargeConsistency
open PerformanceTerm DatedPaymentConsistency Paragraphs RegistryIdentity BookReadings
open PartialPerformanceConsistency (partialOffer)
open Surety (Moment)
open PaymentHistoryConsistency (Receipt PaymentTrace)
open PaymentDirectionConsistency (admissible_of_credit)

variable (c : Contract) (h : Horizon) (start : Moment) (b : Amounts)
  (xs : List Transfer) (rs : List Record) (ok : compile c h start b xs = .ok rs)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
  (key : Side → Discharge.Target K P) (episode : K) (different : distinct key)

theorem admissible_iff :
    (PaymentHistoryConsistency.model K P).admissible (journal c h start b xs key episode) ↔
      ∃ records, compile c h start b xs = .ok records := by
  constructor
  · intro adm
    obtain ⟨out,_,tr⟩ :=
      PaymentHistoryConsistency.payment_history_with_all_receipts _ adm
    obtain ⟨_,_,_,ord,clock,opened,_⟩ := adm
    change h.known.before h.cut = false at clock
    change h.cut.before start = false at opened
    simp only [compile,clock,opened,Bool.or_self,Bool.false_eq_true,if_false]
    exact fromTrace c h clock start xs (initial b) out.1 ord tr
  · rintro ⟨records,pass⟩
    obtain ⟨clock,opened,l,eq⟩ := checked _ _ _ _ _ _ pass
    have tr := trace h clock start b records l (initial b) rfl
    have ord := ordered h start b records l
    rw [eq] at tr ord
    exact ⟨different.1,different.2.1,different.2.2,ord,clock,opened,tr.representable_inputs clock⟩

def certificate (r : Profile) :=
  Witness (PaymentHistoryConsistency.model K P) (journal c h start b xs key episode)
    (finish (initial b) rs,key) ∧
  (review rs r).admissible (assess (date h) r) ∧
  (∃ o, Witness (review rs r) (assess (date h) r) o) ∧
  ∀ o, Witness (review rs r) (assess (date h) r) o → sums rs b o.1 (finish (initial b) rs)

theorem certified (r : Profile) :
    certificate c h start b xs rs key episode r := by
  have allowed := in_scope _ _ _ _ _ _ ok
  have adm : (review rs r).admissible (assess (date h) r) := ⟨allowed,rfl⟩
  refine ⟨history _ _ _ _ _ _ ok key episode different,adm,
    (works (rows rs) r).2 _ adm,?_⟩
  rintro ⟨o,locals⟩ w
  exact totals _ _ _ _ _ _ ok r o locals w

theorem primary_iff :
    (PaymentHistoryConsistency.model K P).admissible (journal c h start b xs key episode) ↔
      ∃ records, compile c h start b xs = .ok records ∧
        certificate c h start b xs records key episode sarbash := by
  rw [admissible_iff _ _ _ _ _ key episode different]
  exact ⟨fun ⟨records,pass⟩ =>
    ⟨records,pass,certified _ _ _ _ _ records pass key episode different sarbash⟩,
    fun ⟨records,pass,_⟩ => ⟨records,pass⟩⟩

end Obligations.Audit.BookPayments
