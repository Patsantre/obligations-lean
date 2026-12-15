import Audit.BookSanctionJoint
import Audit.CourtArchiveRealization

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : Case K P) (ok : valid q)

def range := CourtArchiveRealization.courtRange (hearing q)

theorem range_exact (n : Option Nat) :
    (range q).admits n ↔ Witness PenaltyConsistency.court (hearing q).assessment n :=
  CourtAwardRange.awards_exact _ ((CourtAwardEvidence.facts_exact ..).mp ok.2.1).2 n

theorem unfiled (absent : q.terms.record = none) (n : Option Nat) :
    allowed q n ↔ (range q).admits n :=
  ⟨fun a => (range_exact q ok n).mpr (decision q n a),
    fun w => ⟨((range_exact q ok n).mp w).1,.inl absent⟩⟩

theorem filed {doc n} (present : q.terms.record = some doc)
    (read : (hearing q).readFiled (file q) = .ok n) (x : Option Nat) :
    allowed q x ↔ x = some n := by
  constructor
  · rintro ⟨_,absent|⟨m,e,rfl⟩⟩
    · rw [present] at absent
      contradiction
    · rw [read] at e
      cases e
      rfl
  · rintro rfl
    exact ⟨(filed_witness _ _ ((CourtAwardEvidence.facts_exact ..).mp ok.2.1).2 read).1,
      .inr ⟨n,read,rfl⟩⟩

theorem gap_exact (x : Result) (w : Witness (model q) (atDate q) x) :
    x.combined = none ↔ gap q .court := by
  obtain ⟨a,g⟩ := (witness_iff ..).mp w
  have z := g .combined
  have r := (range_exact q ok _).mpr (decision _ _ a)
  cases e : x.choice with
  | none =>
    rw [e] at a
    simp only [law,e] at z
    exact ⟨fun _ => ⟨a.1.1,a.1.2.1,a.1.2.2.1⟩,fun _ => z⟩
  | some n =>
    simp only [law,e] at z
    rw [z.1]
    constructor
    · intro bad
      contradiction
    · rintro ⟨one,zero,book⟩
      rw [e] at r
      unfold range CourtArchiveRealization.courtRange CourtAwardRange.awards at r
      rw [one,zero,book] at r
      exact False.elim r

end Obligations.Audit.BookSanctions
