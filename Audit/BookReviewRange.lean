import Audit.BookReview

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency
variable {P : Type} [DecidableEq P]

variable (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (limit : Term → Deadline a.holder) (start : Trigger) (time : Allowance)
  (cal : Calendar) (formed cut known : Nat) (events : List (Event P))

inductive Reading where
  | declaration
  | retrospective
  deriving DecidableEq

def facts : Reading → Trigger
  | .declaration => start
  | .retrospective => match start.ruling with
    | none => start
    | some r => if r.availableOn ≤ known then ⟨r.recognizedOccurrence,none⟩ else start

def results (r : Reading) :=
  picks a (limit (.afterEvent (facts start known r) time)) cal formed cut events

def answer (r : Reading) :=
  value a (limit (.afterEvent (facts start known r) time)) cal formed cut events

theorem agreed (out : Pick P) :
    reviewChoiceAfterEvent a limit start time cal formed cut events = .agreed out ↔
      ∀ r, answer a limit start time cal formed cut cut events r = out := by
  have two (p : Reading → Prop) : (∀ r, p r) ↔ p .declaration ∧ p .retrospective :=
    ⟨fun h => ⟨h _,h _⟩,fun h r => by cases r; exact h.1; exact h.2⟩
  rw [two]
  cases h : start.ruling with
  | none => simp [reviewChoiceAfterEvent,h,answer,facts,value]
  | some decision =>
    by_cases ok : decision.availableOn ≤ cut <;>
      simp [reviewChoiceAfterEvent,h,answer,facts,value,ok,reviewedChoice_agreed_iff]

def certain (x : Pick P) :=
  let check := fun r => (results a limit start time cal formed cut known events r).all (· == x)
  check .declaration && check .retrospective

theorem certain_exact (x : Pick P) :
    certain a limit start time cal formed cut known events x = true ↔
      ∀ r y, y ∈ results a limit start time cal formed cut known events r → y = x := by
  simp only [certain,Bool.and_eq_true,List.all_eq_true,beq_iff_eq]
  exact ⟨fun h r => by cases r; exact h.1; exact h.2,fun h => ⟨h _,h _⟩⟩

theorem stable_agreement (x : Pick P)
    (ok : certain a limit start time cal formed cut cut events x = true) :
    reviewChoiceAfterEvent a limit start time cal formed cut events = .agreed x :=
  (agreed ..).mpr (fun r => (certain_exact ..).mp ok r _ (present ..))

def disputed :=
  !(certain a limit start time cal formed cut known events
    (answer a limit start time cal formed cut known events .declaration))

theorem dispute_exact :
    disputed a limit start time cal formed cut known events = true ↔
      ∃ i j x y, x ∈ results a limit start time cal formed cut known events i ∧
        y ∈ results a limit start time cal formed cut known events j ∧ x ≠ y := by
  let base := answer a limit start time cal formed cut known events .declaration
  have mem : base ∈ results a limit start time cal formed cut known events .declaration := present ..
  change (!certain a limit start time cal formed cut known events base) = true ↔ _
  simp only [Bool.not_eq_true']
  constructor
  · intro no
    apply Classical.byContradiction
    intro unique
    have yes := (certain_exact a limit start time cal formed cut known events base).mpr
      (fun r x m => Classical.byContradiction (fun bad => unique ⟨r,.declaration,x,base,m,mem,bad⟩))
    rw [yes] at no
    contradiction
  · rintro ⟨i,j,x,y,h,k,d⟩
    cases test : certain a limit start time cal formed cut known events base with
    | false => rfl
    | true =>
      have one := (certain_exact ..).mp test
      exact False.elim (d ((one i x h).trans (one j y k).symm))

end Obligations.Audit.BookReview
