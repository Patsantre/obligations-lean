import Audit.BookSanctions

namespace Obligations.Audit.BookSanctions
open Consistency Composition BookPayments BookReadings CourtOffsetConsistency
open CalendarPaymentSanctions CourtInterestSettlement Damages
open Surety (Moment)
variable {K P : Type} [DecidableEq K] [DecidableEq P]
variable (q : Case K P) (ok : valid q)

theorem offset_valid (n : Nat) :
    (OffsetDamagesConsistency.model K P).admissible (offset q n) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,full,terms,rest,_,paid,loss⟩ := ok.1
  exact ⟨full,terms,rest,ok.2.2.2.2.2.2.2.2,paid,loss⟩

def ledger : InterestLedger (hearing q) (file q) (account q) {} q.terms.relation := by
  have v := ok.1
  have full : (file q).limit = .full := v.2.2.2.2.2.2.2.2.2.1
  have terms : (file q).limitTerms = none := v.2.2.2.2.2.2.2.2.2.2.1
  let i := q.interest.history
  have records := v.2.2.2.2.2.2.2.2.2.2.2
  have joint := ok.2.2.2.2
  refine ⟨⟨i.restored,q.terms.payments,i.damageRows,i.loss,v.2.2.2.1,records.1,
    joint.2.2.2.2,records.2.2.1,records.2.2.2⟩,
    i.interestRows,price q,max 1 i.loss.net,joint.1,joint.2.1,joint.2.2.1,
    joint.2.2.2.1,?_,records.2.1⟩
  simp [File.boundedDamages,full,terms,Limit.apply,pure,Except.pure,bind,Except.bind]

theorem recompute (n : Nat) :
    jointBalances (hearing q) (file q) n (account q) {} q.terms.relation = .ok (settled q n) := by
  rw [ledger_exact (ledger q ok) n]
  change Except.ok (allocate ⟨(price q).awarded,n,
    min (q.interest.history.loss.net - (price q).awarded - n) (max 1 q.interest.history.loss.net)⟩
      (payments q)) = Except.ok (settled q n)
  rw [Nat.min_eq_left (by omega)]
  rfl

theorem tariff_ok :
    Witness PenaltyConsistency.model ((hearing q).tariffAssessment (tariff q))
      (some q.terms.court.accrued) :=
  tariff_witness _ _ (file q) ((CourtAwardEvidence.facts_exact ..).mp ok.2.1).1 ok.2.2.1

theorem exists_choice : ∃ x, allowed q x := by
  have adm := ((CourtAwardEvidence.facts_exact ..).mp ok.2.1).2
  rcases ok.2.2.2.1 with absent|⟨n,read⟩
  · obtain ⟨x,w⟩ := PenaltyConsistency.court_realizable _ adm
    exact ⟨x,w.1,.inl absent⟩
  · exact ⟨some n,(filed_witness _ _ adm read).1,.inr ⟨n,read,rfl⟩⟩

theorem decision (x : Option Nat) (a : allowed q x) :
    Witness PenaltyConsistency.court (hearing q).assessment x := by
  refine ⟨a.1,?_⟩
  intro _ _ lower bound
  change lower ≤ min q.terms.court.accrued.amount q.terms.court.floor at bound
  cases x with
  | none =>
    have zero : q.terms.court.floor = 0 := a.1.2.1
    change lower = 0
    omega
  | some n => exact Nat.le_trans bound a.1.2.1

end Obligations.Audit.BookSanctions
