import Audit.BookClaimCreditsParts
namespace Obligations.Audit.BookClaimCreditsAgreement
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
variable (k z : Nat) (s : Timing) (law pact : Option Bool)
open BookClaimCreditsParts BookClaimBookCheck BookClaimBookDates
open BookClaimHistoryBalance BookClaimHistoryCounter

theorem passed (pos : 0 < k) (le : z ≤ 29*k) :
    check k z 0 (file k z s law pact).prior = true := by
  obtain ⟨a,b,c,_,d,e,f⟩ := complete k z s law pact pos le
  have g := counter k z s law pact pos le
  obtain ⟨h,i,_⟩ := exactCredits k z s law pact pos le
  change check k z 0 ⟨day 20,ledger k z s law pact,[]⟩ = true
  simp only [check,Setoff.Result.remaining,a,b,c,d,e,f,g,h,i,Except.toOption,Nat.sub_zero]
  simp [entries,Setoff.Result.applied]

theorem agree (pos : 0 < k) (le : z ≤ 29*k) (a : Reading)
    (bar : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity) :
    agreement k z s law pact a := by
  have posted : BookClaimSetoff.posted s law pact a = .ok 0 :=
    (BookClaimSetoffJoint.one ..).mpr (.inl ⟨rfl,bar.elim Or.inl (fun h => .inr (.inl h))⟩)
  unfold agreement readBack
  rw [unchanged _ _ _ _ _ _ bar,posted]
  change some (0,check k z 0 (file k z s law pact).prior) = some (k*0,true)
  rw [passed k z s law pact pos le,Nat.mul_zero]

theorem jointReading (t : Trial data) (a : Reading)
    (bar : a = .sarbash2016 ∨ a = .inclusive322 ∧ s = .maturity)
    (used : Nat) (done : Bool) :
    (readBack t.k t.z s law pact a = some (used,true) ∧
      (done = true ↔ 30*t.k-t.z-used = 0)) ↔
    ∃ q, BookClaimSetoffJoint.outcome s law pact a t q used done := by
  have l := (balances t).2.2.2
  exact reconcile t s law pact a (agree t.k t.z s law pact t.pos (by omega) a bar) used done

end Obligations.Audit.BookClaimCreditsAgreement
