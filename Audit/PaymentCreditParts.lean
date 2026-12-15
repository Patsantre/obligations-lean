import Audit.PaymentJournal
import Audit.BatchCounterExact

namespace Obligations.Audit.PaymentCreditParts
open Delay PaymentCreditWindow ConfirmedCoverage
open Surety (Moment)
open Subsidiary (Portion)
open JournalDelta CoverageMultiplicity
variable {P : Type} [DecidableEq P]
variable (h : Case String P) (t seen : Moment)

def rest := closed (others h t) t seen
def paid := closed {h with ends := h.ends.filter (fun e =>
    e.when == t && e.reason == EndReason.performance)} t seen

theorem memRest (p : Portion) :
    p ∈ rest h t seen ↔ ∃ e ∈ h.ends, (e.when ≠ t ∨ e.reason ≠ .performance) ∧
      h.confirmedAt t seen .atEvent e ∧ e.part = p := by
  rw [rest,member]
  simp [others,List.mem_filter,Case.confirmedAt,and_assoc]

theorem memPaid (p : Portion) :
    p ∈ paid h t seen ↔ ∃ e ∈ h.ends, e.when = t ∧ e.reason = .performance ∧
      h.confirmedAt t seen .atEvent e ∧ e.part = p := by
  rw [paid,member]
  simp [List.mem_filter,Case.confirmedAt,and_assoc]

theorem partitioned (p : Portion) :
    p ∈ closed h t seen ↔ p ∈ rest h t seen ∨ p ∈ paid h t seen := by
  rw [member,memRest,memPaid]
  constructor
  · rintro ⟨e,m,fact,rfl⟩
    by_cases time : e.when = t
    · by_cases reason : e.reason = .performance
      · exact .inr ⟨e,m,time,reason,fact,rfl⟩
      exact .inl ⟨e,m,.inr reason,fact,rfl⟩
    exact .inl ⟨e,m,.inl time,fact,rfl⟩
  rintro (⟨e,m,_,fact,rfl⟩|⟨e,m,_,_,fact,rfl⟩) <;> exact ⟨e,m,fact,rfl⟩

theorem earlier (x : Moment) :
    x.before t = true ↔ x ≠ t ∧ t.before x = false := by
  cases t
  cases x
  simp [Moment.before]
  omega

theorem alone (no : tied h t = false) (p : Portion) :
    p ∈ rest h t seen ↔ p ∈ SideCoverage.closed .beforeEvent h t seen := by
  rw [memRest,SideCoverage.member]
  constructor
  · rintro ⟨e,m,diff,⟨ref,atTime,known⟩,rfl⟩
    have ne : e.when ≠ t := by
      intro eq
      have yes : tied h t = true := List.any_eq_true.mpr
        ⟨e,List.mem_filter.mpr ⟨m,by simp [ref]⟩,by simp [eq,diff.resolve_left (by simp [eq])]⟩
      rw [no] at yes; contradiction
    exact ⟨e,m,⟨ref,(earlier t _).mpr ⟨ne,by simpa [Side.reached] using atTime⟩,known⟩,rfl⟩
  rintro ⟨e,m,⟨ref,time,known⟩,rfl⟩
  obtain ⟨ne,le⟩ := (earlier t _).mp time
  exact ⟨e,m,.inl ne,⟨ref,by simp [Side.reached,le],known⟩,rfl⟩

theorem priorBalance (start : h.schedule.opens ≠ t) :
    basis h h.whole seen t = balance h.whole (rest h t seen) := by
  unfold basis
  cases tie : tied h t with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true,if_false,prior,(beq_eq_false_iff_ne ..).mpr (Ne.symm start)]
    unfold balance
    congr 1
    apply PortionPartitionConsistency.covered_ext
    intro u _ _
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,alone h t seen tie]

theorem amount (start : h.schedule.opens ≠ t) :
    credit h h.whole seen t + priorOverlap h.schedule.units (rest h t seen) (paid h t seen) =
      net h.schedule.units (paid h t seen) := by
  let n := h.schedule.units
  have grow := BookGrowth.count n (rest h t seen) (closed h t seen)
    (fun p m => (partitioned h t seen p).mpr (.inl m))
  have delta := JournalDelta.difference n (rest h t seen) (closed h t seen) (paid h t seen)
  obtain ⟨other,_,missing⟩ := BatchCounterExact.corrections n _ _ _ (partitioned h t seen)
  have cap : net n (closed h t seen) ≤ n := by
    simpa [net] using BookCoverage.covered_le ⟨0,n⟩ (closed h t seen)
  rw [credit,priorBalance h t seen start]
  change n - 0 - net n (rest h t seen) - (n - 0 - net n (closed h t seen)) +
    priorOverlap n (rest h t seen) (paid h t seen) = net n (paid h t seen)
  omega

end Obligations.Audit.PaymentCreditParts
