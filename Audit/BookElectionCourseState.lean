import Audit.BookElectionCourseRight
namespace Obligations.Audit.BookElectionCourse
open BookSlot BookStart ChoiceTiming ChoiceOfPerformance Consistency
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open Composition

def marks (c : Course) := [0,c.due+1,c.start.getD 0,c.credit.getD 0]

theorem stay (c : Course) (r : Policy) (d : Nat) (u : d+1 ∉ marks c) :
    state c r (d+1) = state c r d := by
  simp only [marks,List.mem_cons,not_or] at u
  have e : c.due < d+1 ↔ c.due < d := by omega
  have b : begun c r (d+1) = begun c r d := by
    cases k : c.start with
    | none => simp [begun,k,Option.any]
    | some n =>
      have ne : d+1 ≠ n := by simpa [k] using u.2.2.1
      simp [begun,k,Option.any,show n ≤ d+1 ↔ n ≤ d by omega]
  have g : c.credit.any (fun k => decide (k ≤ d+1)) = c.credit.any (fun k => decide (k ≤ d)) := by
    cases k : c.credit with
    | none => rfl
    | some n =>
      have ne : d+1 ≠ n := by simpa [k] using u.2.2.2.1
      simp [Option.any,show n ≤ d+1 ↔ n ≤ d by omega]
  simp only [state,finished,b,g,e]

def sameCourse (c v : Course) := [Policy.byDeadline,.lateAllowed].all fun r =>
  (marks c ++ marks v).all fun d => decide (state c r d = state v r d)

theorem sameExact (c v : Course) : sameCourse c v = true ↔ state c = state v := by
  simp only [sameCourse,List.all_eq_true,decide_eq_true_eq,BookReceiveRegister.inBoth]
  constructor
  · intro h
    funext r d
    have all := h r (by cases r <;> simp)
    induction d with
    | zero => exact all 0 (by simp [marks])
    | succ d ih =>
      by_cases u : d+1 ∈ marks c ∨ d+1 ∈ marks v
      · exact all _ u
      rw [not_or] at u
      rw [stay c r d u.1,stay v r d u.2,ih]
  intro e r _ d _
  rw [e]

def contract : Facultative Bool := ⟨false,true,by decide⟩
def follows (c : Course) (z : Policy → Nat → State) :=
  ∀ r d, (d ≤ c.due → z r d = state c r d) ∧
    (c.due < d → Witness (model contract) (checkAt c d r) (z r d)) ∧
    (begun c r d = true → ∀ n, d ≤ n → z r n ≠ .claimMain) ∧
    (z r d = .discharged → ∀ n, d ≤ n → z r n = .discharged) ∧
    ¬ (model contract).satisfies (z r d) (.demand true) true

theorem followsExact (c : Course) (z : Policy → Nat → State) : follows c z ↔ z = state c := by
  constructor
  · intro h
    funext r d
    by_cases early : d ≤ c.due
    · exact (h r d).1 early
    exact ((h r d).2.1 (by omega)).1
  rintro rfl r d
  exact ⟨fun _ => rfl,fun l => (unified _ _ (admissible _ _ _ l _) _).mpr rfl,
    after_start c r d,finality c r d,no_substitute contract c r d⟩

end Obligations.Audit.BookElectionCourse
