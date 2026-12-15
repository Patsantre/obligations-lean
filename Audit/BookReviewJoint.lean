import Audit.BookReviewRange

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency
variable {P : Type} [DecidableEq P]

structure History (a : ChoiceOfPerformance.Alternative P) where
  limit : Term → Deadline a.holder
  start : Trigger
  time : Allowance
  calendar : Calendar
  formed : Nat
  events : List (Event P)

variable (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (b : Assessment (History a) Unit)

def listFor (r : Reading) :=
  let h := b.history
  results a h.limit h.start h.time h.calendar h.formed b.cut.day b.knownThrough.day h.events r

def openQuestion :=
  let h := b.history
  disputed a h.limit h.start h.time h.calendar h.formed b.cut.day b.knownThrough.day h.events

def first :=
  let h := b.history
  answer a h.limit h.start h.time h.calendar h.formed b.cut.day b.knownThrough.day h.events .declaration

theorem unified :
    (∃ o, ∀ r x, x ∈ listFor a b r → x = o) ↔ openQuestion a b = false := by
  have eq : openQuestion a b = true ↔ ∃ i j x y,
      x ∈ listFor a b i ∧ y ∈ listFor a b j ∧ x ≠ y := dispute_exact ..
  constructor
  · rintro ⟨o,all⟩
    cases t : openQuestion a b with
    | false => rfl
    | true =>
      obtain ⟨i,j,x,y,h,k,d⟩ := eq.mp t
      exact False.elim (d ((all i x h).trans (all j y k).symm))
  · intro no
    refine ⟨first a b,fun r x m => Classical.byContradiction (fun bad => ?_)⟩
    have yes := eq.mpr ⟨r,.declaration,x,first a b,m,present ..,bad⟩
    rw [yes] at no
    contradiction

def strict (scope : Assessment (History a) Unit → Prop) :
    Model (History a) Unit Reading Unit (Pick P) (Pick P) where
  admissible := scope
  possible t o := o ∈ listFor a t .declaration
  derives t r _ x := x ∈ listFor a t r
  satisfies o _ x := x = o
  gap t _ := openQuestion a t = true

theorem strict_iff (scope : Assessment (History a) Unit → Prop) :
    JointlyRealizable (strict a scope) ↔ ∀ t, scope t → openQuestion a t = false := by
  constructor
  · intro ok t allowed
    obtain ⟨o,_,w⟩ := ok t allowed
    exact (unified a t).mp ⟨o,fun r x => w r () x⟩
  · intro all t allowed
    obtain ⟨o,w⟩ := (unified a t).mpr (all t allowed)
    have mem : first a t ∈ listFor a t .declaration := present ..
    rw [w _ _ mem] at mem
    exact ⟨o,mem,fun r _ x => w r x⟩

def justified (r : Reading) (x : Pick P) :=
  let h := b.history
  let l := h.limit (.afterEvent (facts h.start b.knownThrough.day r) h.time)
  match x with
  | none => ∀ e, ¬ recorded a l h.calendar h.formed b.cut.day h.events e
  | some (d,p) => ∃ e, earliest a l h.calendar h.formed b.cut.day h.events e ∧ e.day = d ∧
      Composition.Witness (ChoiceConsistency.alternative P)
        (ElectionDeclaration.assessment a e.priorStage e.initiative e.selected ⟨d,0⟩ b.knownThrough)
          (some p)

theorem justified_iff (r : Reading) (x : Pick P) :
    justified a b r x ↔ x ∈ listFor a b r := by
  cases x with
  | none => exact (picks_none ..).symm
  | some pair =>
    cases pair
    exact (registered_pick _ _ _ _ _ _ _ _ b.knownThrough).symm

def reports : Model (History a) Unit Reading (Reading × Pick P) Bool (Reading → Pick P → Prop) where
  admissible t := t.knownThrough.before t.cut = false
  possible t o := ∀ r x, o r x ↔ justified a t r x
  derives t r x v := r = x.1 ∧ v = decide (x.2 ∈ listFor a t r)
  satisfies o x v := v = true ↔ o x.1 x.2
  gap t x := x.2 ∈ listFor a t x.1 ∧ openQuestion a t = true

theorem separated : JointlyRealizable (reports a) := by
  intro t _
  refine ⟨fun r x => x ∈ listFor a t r,fun r x => (justified_iff a t r x).symm,?_⟩
  rintro r x v ⟨rfl,rfl⟩
  exact decide_eq_true_iff _

end Obligations.Audit.BookReview
