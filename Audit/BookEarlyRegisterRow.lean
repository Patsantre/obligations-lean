import Audit.BookTermRegisterComplete
import Audit.BookEarlyTests
namespace Obligations.Audit.BookEarlyRegister
open PerformanceTerm TimingOfSale EarlyPerformanceConsistency Consistency Composition
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

structure Version where
  grounds : BookEarly.Grounds
  parties : BookTerms.Parties
  accepted : Bool
  safe : Bool

def mode (v : Version) (either : Bool) := BookEarly.policy v.grounds v.parties either

structure Row where
  timing : TenderTiming
  accepted : Bool
  review : Bool
  deriving DecidableEq

variable (w : Window) (v : Version) (b : Bool) (d n : Nat)
def hearing : Assessment History Unit :=
  ⟨⟨w,mode v b,0,Nat.zero_le _,d,v.accepted,v.safe⟩,⟨d+n,0⟩,⟨d+n,0⟩,()⟩

def row : Row :=
  ⟨classify w (mode v b) d,v.accepted,review (hearing w v b d 0).history⟩

def atCut (w : Window) (d n : Nat) (r : Row) : Outcome :=
  ⟨r.timing,decide (w.last ≤ d+n) && !r.accepted,r.review⟩

def resolves (r : Row) :=
  ∀ n, Witness early (hearing w v b d n) (atCut w d n r) ∧
    (early.gap (hearing w v b d n) .breachOfGoodFaith ↔ r.review = true) ∧
    ∀ yes, ¬ early.derives (hearing w v b d n) () .breachOfGoodFaith (.answer yes)

theorem resolvesExact (r : Row) : resolves w v b d r ↔ r = row w v b d := by
  have valid (k : Nat) : early.admissible (hearing w v b d k) :=
    ⟨by simp [hearing,Surety.Moment.before],Nat.zero_le _,Nat.le_add_right _ _⟩
  constructor
  · intro h
    have e := BookEarly.forced _ _ (h w.last).1
    have eq : atCut w d w.last r = atCut w d w.last (row w v b d) := e
    generalize row w v b d = u at eq ⊢
    cases r
    cases u
    have cancel (a b : Bool) : ((!a) = !b) ↔ a = b := by cases a <;> cases b <;> decide
    simpa [atCut,Nat.le_add_left,cancel] using eq
  rintro rfl k
  have validRow := (BookEarly.exact_result _ (valid k) (atCut w d k (row w v b d))).mpr rfl
  have gap := BookEarly.open_question _ _ validRow
  exact ⟨validRow,gap.1,gap.2.2⟩

theorem regime :
    row w v false d ≠ row w v true d ↔
      d < w.first ∧ v.parties.actor ≠ v.parties.other ∧
        v.grounds.restriction.isSome = v.grounds.permission.isSome := by
  rw [← BookEarly.permission_split,← BookEarly.timing_diff]
  constructor
  · intro h e
    apply h
    simp [row,review,hearing,mode,e]
  exact fun k e => k (congrArg Row.timing e)

end Obligations.Audit.BookEarlyRegister
