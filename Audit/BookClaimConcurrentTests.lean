import Audit.BookClaimConcurrentPost
namespace Obligations.Audit.BookClaimConcurrentTests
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
open BookClaimConcurrentPayment
open BookClaimConcurrentJoint

open BookClaimConcurrentPost
open BookClaimSetoffJoint (enabled)

def precise (k z : Nat) (s : Timing) (a : Reading) :=
  post (file k z s (some false) (some false)) a = .ok (result k z s)

theorem actual (pos : 0 < k) (le : z ≤ 29*k) (a : Reading)
    (yes : enabled s (some false) (some false) a)
    (p : precise k z s a) :
    ∃ l, post (file k z s (some false) (some false)) a = .ok l ∧
      BookStrict.lawful (file k z s (some false) (some false)) l ∧
      outcome l.book k z k ∧ (l.remaining main (day 20) = .ok 0 ↔ z = 29*k) ∧
      ∀ done, BookClaimSetoffJoint.outcome s (some false) (some false) a
        ⟨k,z,[BookClaimBookParts.late k z],pos,BookClaimBookModel.realizable k z (by omega)⟩
        1 (l.applied "n") done ↔ (done = true ↔ l.remaining main (day 20) = .ok 0) := by
  obtain ⟨_,paid,closed⟩ := linked k z k s (some false) (some false) pos le (Nat.le_refl _)
    a (result k z s) p rfl
  rw [and_iff_left rfl] at closed
  refine ⟨_,p,BookClaimBook.preserved _ _ _ _ _ _ _ p,paid,closed,?_⟩
  intro done
  rw [BookClaimSetoffJoint.classify,closed]
  have used : (result k z s).applied "n" = k := by
    change 0+k = k
    omega
  simp [yes,used,Nat.mul_comm k 29]

theorem edge (a : Reading) (yes : enabled s (some false) (some false) a) :
    precise 1 29 s a := by
  cases s <;> cases a <;> first | exact boundary.1 | exact boundary.2 _ |
    simp [enabled,BookClaimSetoffJoint.banned] at yes

theorem witness (a : Reading) (yes : enabled s (some false) (some false) a) :
    ∃ l, post (file 1 29 s (some false) (some false)) a = .ok l ∧
      l.remaining main (day 20) = .ok 0 ∧
      Forgiveness.fullPayment l.book main (day 20) (day 20) = .ok none ∧
      BookClaimCreditsParts.paid l.book 1 29 := by
  obtain ⟨l,h,_,o,c,_⟩ := actual 1 29 s (by decide) (by decide) a yes (edge s a yes)
  exact ⟨l,h,c.mpr rfl,o.2.1.1,o.1⟩

end Obligations.Audit.BookClaimConcurrentTests
