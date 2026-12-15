import Audit.BookClaimConcurrentOrder
namespace Obligations.Audit.BookClaimConcurrentPayment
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
open BookClaimConcurrent
open BookClaimConcurrentRun
open BookClaimConcurrentBook
open BookClaimConcurrentCalendar
variable (k z w : Nat)
open BookClaimConcurrentEvents
open BookClaimConcurrentOrder
variable (s : Timing) (law pact : Option Bool)

theorem observations (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (p : Portion) (ord : p.lo ≤ p.hi) (hi : p.hi ≤ 290*k) :
    let h := target k z w
    moves h p (p.hi-p.lo) (left p (early k z)) (left p (together k z w)) ∧
    amount (cash h) p 12 .atEvent (left p (paidOnly k z)) ∧
    amount (other h) p 12 .atEvent (left p (offsetOnly k z w)) := by
  obtain ⟨_,ok,rest,a,b,c,d,m,_,f⟩ := verified k z w pos le bound
  obtain ⟨_,good,_,_,_,endAll⟩ := mainStages k z pos le
  have x := atTime main (290*k) 10 11 .beforeEvent (together k z w) [] rfl rfl (ok _ _) a p ord hi
  rw [zero p ord] at x
  refine ⟨⟨x,atTime main (290*k) 10 11 .atEvent (together k z w) _ rfl rfl (ok _ _) b p ord hi,
    atTime main (290*k) 10 12 .beforeEvent (together k z w) _ rfl rfl (ok _ _) c p ord hi,
    atTime main (290*k) 10 12 .atEvent (together k z w) _ rfl rfl (ok _ _) d p ord hi⟩,?_,?_⟩
  · change amount (plain main (290*k) 10 20 (cash (target k z w)).ends) _ _ _ _
    rw [m]
    exact atTime main (290*k) 10 12 .atEvent (paidOnly k z) _ rfl rfl (good _ _) endAll p ord hi
  · exact atTime main (290*k) 10 12 .atEvent (other (target k z w)).ends _ rfl rfl
      (rest _ _) f p ord hi

theorem same (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k)
    (ext : Extent) (p : Portion) (ord : p.lo ≤ p.hi) (hi : p.hi ≤ 290*k)
    (rng : (base k).range ext = .ok p) :
    (combined k z w s law pact).performanceCredits main ext (day 20) (day 20) =
      (ledger k z s law pact).performanceCredits main ext (day 20) (day 20) := by
  obtain ⟨a,b,c⟩ := observations k z w pos le bound p ord hi
  have after := BookClaimConcurrentCalendar.calendar (combined k z w s law pact) main (base k)
    ext p _ _ _ _ rfl rng (histories k z w s law pact pos le bound).1
    (verified k z w pos le bound).1 a _ _ b c (independent k z w pos le bound p ord)
  have before := BookClaimCreditsRead.read (ledger k z s law pact) main (290*k) 10 _ _ rfl
    (BookClaimHistoryRead.read k z s law pact pos le).1 (mainStages k z pos le)
    (by intro t; cases t <;> rfl) (by intro t; cases t <;> rfl) ext p ord hi rng
  exact after.trans before.symm

theorem priceSame (pos : 0 < k) (le : z ≤ 29*k) (bound : w ≤ k) :
    (combined k z w s law pact).performanceCredits price .whole (day 20) (day 20) =
      (ledger k z s law pact).performanceCredits price .whole (day 20) (day 20) := by
  have h := (histories k z w s law pact pos le bound).2
  have old := (BookClaimHistoryRead.read k z s law pact pos le).2.1
  unfold snapshot at h old
  have a : (combined k z w s law pact).findDuty price = .ok (sale k) := rfl
  have b : (ledger k z s law pact).findDuty price = .ok (sale k) := rfl
  rw [Book.performanceCredits,Book.performanceCredits,a,b,h,old]

end Obligations.Audit.BookClaimConcurrentPayment
