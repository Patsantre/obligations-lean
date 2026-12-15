import Audit.BookEarlyRegisterOffset
namespace Obligations.Audit.BookEarlyRegister
open PerformanceTerm TimingOfSale EarlyPerformanceConsistency Consistency
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

abbrev Case := BookTermRegister.Case × Version
abbrev Both := Option (Row × Row)
abbrev Entry := Both × Both × Both

def readAt (v : Version) (d : Nat) : Schedule → Both
  | .determined w => some (row w v false d,row w v true d)
  | _ => none

def valid (v : Version) (d : Nat) (s : Schedule) (y : Both) :=
  match s with
  | .determined w => ∃ a b, y = some (a,b) ∧ test w v false d a ∧ test w v true d b
  | _ => y = none

theorem validExact (v : Version) (d : Nat) (s : Schedule) (y : Both) :
    valid v d s y ↔ y = readAt v d s := by
  cases s <;> simp [valid,readAt,testExact]

def entry (v : Version) (d : Nat) (s : BookTermRegister.Entry) : Entry :=
  (readAt v d s.1.1,readAt v d s.2.1.1,readAt v d s.2.2.1)

def report (v : Version) (d : Nat) (s : BookTermRegister.Entry) (e : Entry) :=
  valid v d s.1.1 e.1 ∧ valid v d s.2.1.1 e.2.1 ∧ valid v d s.2.2.1 e.2.2

theorem reportExact (v : Version) (d : Nat) (s : BookTermRegister.Entry) (e : Entry) :
    report v d s e ↔ e = entry v d s := by
  rcases e with ⟨a,b,c⟩
  simp only [report,entry,validExact,Prod.mk.injEq]

variable (v u : Version) (d : Nat)
theorem stepRow (w : Window) (b : Bool) (h : row w v b d = row w u b d) :
    row w v b (d+1) = row w u b (d+1) := by
  have e : v.accepted = u.accepted := congrArg Row.accepted h
  by_cases a : d+1 < w.first
  · have k : d < w.first := by omega
    simpa [row,review,hearing,classify,a,k] using h
  simp [row,review,hearing,classify,a,e]
  split <;> simp [show (TenderTiming.afterDeadline == .earlyWithoutRight) = false from rfl,
    show (TenderTiming.withinPeriod == .earlyWithoutRight) = false from rfl]

theorem stepRead (s : Schedule) (h : readAt v d s = readAt u d s) :
    readAt v (d+1) s = readAt u (d+1) s := by
  cases s <;> try rfl
  simp only [readAt,Option.some.injEq,Prod.mk.injEq] at h ⊢
  exact ⟨stepRow _ _ _ _ _ h.1,stepRow _ _ _ _ _ h.2⟩

theorem stepEntry (s : BookTermRegister.Entry) (h : entry v d s = entry u d s) :
    entry v (d+1) s = entry u (d+1) s := by
  simp only [entry,Prod.mk.injEq] at h ⊢
  exact ⟨stepRead _ _ _ _ h.1,stepRead _ _ _ _ h.2.1,stepRead _ _ _ _ h.2.2⟩

def result (x : Case) (d : Nat) := entry x.2 d (BookTermRegister.result x.1 d)
def agree (x y : Case) :=
  (BookTermRegister.dates x.1.1 x.1.2).all fun d => decide (result x d = result y d)

theorem agreeExact (x y : Case) (h : BookTermRegister.result x.1 = BookTermRegister.result y.1) :
    agree x y = true ↔ result x = result y := by
  simp only [agree,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro all
    funext i
    induction i with
    | zero => exact all 0 (by simp [BookTermRegister.dates,BookReceiveRegister.events])
    | succ i ih =>
      by_cases t : i+1 ∈ BookTermRegister.dates x.1.1 x.1.2
      · exact all _ t
      have e : BookTermRegister.result x.1 (i+1) = BookTermRegister.result x.1 i :=
        BookTermRegister.staticEntry _ _ _ t
      simp only [result,← h,e] at ih ⊢
      exact stepEntry _ _ _ _ ih
  intro e i _
  rw [e]

end Obligations.Audit.BookEarlyRegister
