import Audit.BookEditionsCase
namespace Obligations.Audit.BookEditionsTests
open BookEditionsCase
open BookEditions
open BookAfterCut BookAfterCutOrder
open BookJointChoice (bind_mem)
open BookSameData (Facts Choice Expenses)
open BookAuthorArchive (Journal)
open Surety (Filing)
open SuretyConsistency (FilingBounds)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000


open BookSameData (bill minorFile firstDay claim)
open Consistency
def points : List BookBeneficiary.Point := [⟨410,25⟩,⟨420,35⟩]

def doc (day amount : Nat) (events : List (Nat × Nat)) : Document :=
  ⟨{BookFill.ChargeTests.suit with atTime := ⟨day,0⟩, principalClaimed := amount},events⟩

def dispute (a b : Nat) := [doc 3 700 [(9,100),(8,a),(7,50),(8,b),(8,b)]]
def caseAt (a b n : Nat) : Request minorFile payments9 := one early (dispute a b) n

theorem base : background bill [] points payments9 := by
  refine ⟨?_,?_,by decide,⟨3,rfl⟩,⟨7,rfl⟩⟩
  · simp [fresh,payments9,BookFill.ChargeTests.endDate]
  simp [points]

variable (r : Policy)
theorem forced (n : Nat) : robust bill [] points r (caseAt 200 500 n) ↔ n = 200 := by
  unfold caseAt
  rw [interval105 _ _ _ _ firstDay,and_iff_right base]
  change (200 ≤ n ∧ n ≤ 200) ↔ _
  omega

theorem impossible (n : Nat) : ¬ robust bill [] points r (caseAt 100 700 n) := by
  unfold caseAt
  rw [interval105 _ _ _ _ firstDay,and_iff_right base]
  change ¬(400 ≤ n ∧ n ≤ 100)
  omega

theorem gap : ∃ n m, robust bill [] points r (caseAt 300 500 n) ∧
    robust bill [] points r (caseAt 300 500 m) ∧ n ≠ m := by
  apply (gap105 _ _ _ _ firstDay early (dispute 300 500)).mpr
  exact ⟨base,show 200 < 300 by decide⟩

theorem live :
    ∃ a, (model (ps := payments9) bill [] points r firstDay).admissible a ∧
      a.history early (dispute 200 500) 200 := by
  let a : Assessment (Request minorFile payments9) Unit :=
    ⟨caseAt 200 500 200,BookFill.ChargeTests.endDate,BookBankGap.actual.known,()⟩
  have ok := (joint105 _ _ _ _ firstDay _).mp ((forced r 200).mpr rfl)
  have time : ∀ t docs n, a.history t docs n → t.day ≤ a.knownThrough.day := by
    rintro t docs n ⟨eq,_,_⟩
    subst t
    change early.day ≤ BookBankGap.actual.known.day
    decide
  exact ⟨a,⟨rfl,rfl,by change firstDay.day ≤ BookBankGap.actual.known.day; decide,time,ok⟩,
    rfl,rfl,rfl⟩

def collision : BookEditionsCase.Batch minorFile payments9 :=
  [(early,[doc 7 700 [(8,200),(8,300),(8,500)]],0),(early,[doc 7 300 []],300)]

theorem middle :
    BookAfterCutCase.solved minorFile payments9 bill [] points .common
      (inputs extremes (requested collision)) ∧
    ¬ robust bill [] points .common (requested collision) := by
  rw [←compile,←BookAfterCutCase.decision105 _ _ _ _ _ _ firstDay,
    ←decision105 _ _ _ _ firstDay]
  decide

end Obligations.Audit.BookEditionsTests
