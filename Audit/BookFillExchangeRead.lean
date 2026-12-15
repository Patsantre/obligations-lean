import Audit.BookFillExchange
namespace Obligations.Audit.BookExchange
open Consistency Composition ReciprocalPerformance
private theorem open_exchange_day (d : Nat) : PerformanceTerm.Calendar.lastDay {} d = d := by
  obtain ⟨low,_,early⟩ := PerformanceTerm.Calendar.firstOpenAtOrAfter {} d
  by_cases lt : d < PerformanceTerm.Calendar.lastDay {} d
  · have bad := early d (Nat.le_refl _) lt
    contradiction
  · omega

variable {P : Type} (l : BookDeposit.Ledger P) (positive : 0 < l.price)

variable (paid day : Nat)
theorem admissible (mature : l.cut.day ≤ day) :
    ReciprocalConsistency.model.admissible (assessment l positive paid day) := by
  have good : ReciprocalConsistency.model.admissible (assessment l positive paid day) := by
    refine ⟨by simp [assessment,Surety.Moment.before],rfl,(PerformanceTerm.Window.mk l.cut.day l.cut.day (Nat.le_refl _)).extendEnd {},rfl,?_⟩
    change PerformanceTerm.Calendar.lastDay {} l.cut.day ≤ day
    rw [open_exchange_day]
    exact mature
  exact good
end Obligations.Audit.BookExchange

namespace Obligations.Audit.BookFill
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Surety (Moment)
open BookLodging
variable {P : Type} [DecidableEq P] {bill : BookDeposit.Ledger P} {w : GroupFile bill}
variable (e : ExchangeCase w) (t : BookReadings.Terms) (r : Profile)
local notation "D" => e.order.asOf
local notation "F" => e.full
local notation "J" => exchangeBlock P
local notation "S" => exchangeSource e

theorem exchange_valid : Block.valid t r J S := by
  have clock (m : Moment) : m.before m = false := by simp [Moment.before]
  intro i
  cases i
  · exact clock _
  · exact clock _
  · exact BookExchange.admissible bill e.positive e.paid D e.mature

theorem ExchangeCase.total (bound : bill.plan.paid ≤ bill.price) :
    e.paid + e.balance = bill.price := by
  have endSum := (BookDeposit.summary bill bound).2.2.1
  obtain ⟨_,_,_,_,total,_⟩ :=
    (deposit_exact w.pool e.order e.receipt e.balance).mpr ⟨e.lodged,rfl⟩
  have enough := w.pool.unpaid
  unfold ExchangeCase.paid
  unfold BookCoDebtors.remaining at total enough
  omega

variable (y : (exchangeBlock P).values)

def exchangeReading :=
  (∀ q, y .reciprocal q ↔ 0 < q ∧ q ≤ e.balance) ∧
  (y .condition).1 = BookOmission.status bill e.clause F D ∧
  match BookOmission.decision bill e.clause F D r with
  | .error err => err = .evidenceMissing ∧ (y .condition).1 = .evidenceMissing
  | .ok (day,fee) => (y .condition).1 ≠ .evidenceMissing ∧
    (y .notice).effective = day.isSome ∧ (y .notice).incurred = fee ∧
    (fee = none ↔ UnilateralConsistency.exerciseModel.gap
      (BookOmission.check bill e.clause F D r) .payment)

theorem exchange_read (bound : bill.plan.paid ≤ bill.price) (h : Block.solved t r J S y) :
    exchangeReading e r y := by
  have same := Block.cell_unique t r J S (exchange_valid e t r)
  obtain ⟨result,wr,law⟩ := BookExchange.read bill e.positive e.paid D e.balance e.mature (e.total bound)
  obtain ⟨⟨wc,_⟩,test⟩ := BookOmission.read bill e.clause F D r e.mature
  unfold exchangeReading
  rw [same .reciprocal (h .reciprocal) wr,same .condition (h .condition) wc]
  refine ⟨fun q => (law q).2,rfl,?_⟩
  cases eq : BookOmission.decision bill e.clause F D r with
  | error err => rw [eq] at test; exact test
  | ok pair =>
    obtain ⟨day,fee⟩ := pair
    rw [eq] at test
    obtain ⟨known,wn,gap⟩ := test
    rw [same .notice (h .notice) wn]
    exact ⟨known,rfl,rfl,gap⟩

end Obligations.Audit.BookFill
