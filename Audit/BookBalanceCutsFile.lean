import Audit.BookLossCutsComplete
import Audit.BookCeilingTests
import Audit.BookPointLossBack
namespace Obligations.Audit.BookBalanceCuts
open Damages BookLossCuts CourtInterestSettlement
open Surety (Moment)
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option quotPrecheck false

open Damages.DefaultInterest

def unpaid (d : Nat) := if d ≤ 30 then 0 else if d ≤ 33 then 500 else 0

theorem episode (d : Nat) (lo : 30 < d) (hi : d ≤ 36) :
    d ≤ 33 ↔ ∃ start, start ∈ episodeStarts unpaid 30 36 ∧ inEpisode unpaid start d ∧
      ∀ other, other ∈ episodeStarts unpaid 30 36 → inEpisode unpaid other d → other = start := by
  rw [← episode_partition unpaid 30 36 d rfl lo hi]
  by_cases h : d ≤ 33 <;> simp [unpaid,Nat.not_le.mpr lo,h]

def termsFor (both : ClaimTransfer.Statutory.Evidence) : CompoundTerms String String :=
  {ref := CoverDamageExamples.endWork.ref,basis := .agreement "пункт" both,
   applicable := proved 31,dueAtClose := fun d => d == 32,onOverdueInterest := fun _ => .liable}

theorem compounded (u : Moment) :
    (termsFor (proved 32)).allowed (termsFor (proved 32)).ref u = .ok true ↔
      u.before (day 32) = false := by
  rw [BookPointLoss.compound (termsFor (proved 32)) u "пункт" (proved 32) rfl]
  simp [termsFor,proved,ClaimTransfer.Statutory.Evidence.atTime,day,Moment.before]
  all_goals (try split) <;> (try split) <;> (try simp_all) <;> omega

def floors (i : Nat) := checkFloor (Key := String) 100 i
theorem threshold (i : Nat) : floors i = .ok i ↔ 100 ≤ i := by
  constructor
  · exact fun h => acceptedAwardMeetsFloor h
  · intro h
    simp [floors,checkFloor,Nat.not_lt.mpr h]

def due (i : Nat) : AmountsDue := ⟨i,0,500+uncoveredLoss i 150⟩
theorem sumDue (i : Nat) : (due i).total = 500 + max i 150 := by
  have h := interestAndUncoveredLoss i 150
  simp only [due,AmountsDue.total]
  omega

def paid (n : Nat) : AmountsDue := ⟨0,n,0⟩
def rest (i n : Nat) := allocate (due i) (paid n)

theorem cleared (i n : Nat) :
    (rest i n).penalty = 0 ∧ (rest i n).total = 500+max i 150-n ∧
      (rest i n).interest = min i (500+max i 150-n) := by
  unfold rest
  rw [BookTriple.penalty,BookTriple.interest,conservation,sumDue]
  simp [due,paid,AmountsDue.total,uncoveredLoss]

end Obligations.Audit.BookBalanceCuts
