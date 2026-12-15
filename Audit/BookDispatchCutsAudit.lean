import Audit.BookDispatchCutsFile
namespace Obligations.Audit.BookDispatchCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Commencement
open BookPairCuts BookAutonomyCuts BookDispatch
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

inductive Finding where | ready | badOrder | notOpen deriving DecidableEq

def scan (f : File Nat Nat) : Finding :=
  match f.stateAt ⟨15,3⟩ with
  | .ok _ => .ready
  | .error .chronology => .badOrder
  | .error _ => .notOpen

def check (m : Mode) (t : Nat) :=
  if m == .draft || 3 < t then Finding.badOrder
  else if m == .waitReceipt then .notOpen else .ready

theorem scanExact (m : Mode) (p : Point) :
    scan (casesAt m (ordinal p)) = check m (ordinal p) := by
  cases m <;> cases p <;> rfl

def timely (s : Stamp) :=
  ∀ i, BookDispatch.le (orderAt s i) stepTime

theorem timelyExact (s : Stamp) :
    strict s (.exact stepTime) = .ok true ↔ timely s := by
  rw [precise]
  simp [timely,Stamp.exact,orderAt]

theorem test (p : Point) :
    timely ⟨14,some (ordinal p)⟩ ↔ ordinal p ≤ 3 := by
  rw [← timelyExact]
  cases p <;> first | exact iff_of_true rfl (by decide) | exact iff_of_false (by intro e; cases e) (by decide)

def classify : Row → Pattern
  | (Except.ok (some _),_,_) => .early
  | (_,Except.error _,_) => .intervening
  | (_,_,Except.error _) => .outOfOrder
  | _ => .silent

theorem distinctRows (x y : Pattern) : due x = due y ↔ x = y := by
  have e (z : Pattern) : classify (due z) = z := by cases z <;> rfl
  exact ⟨fun h => (e x).symm.trans ((congrArg classify h).trans (e y)),congrArg due⟩

end Obligations.Audit.BookDispatchCuts
