import Audit.BookReviewJoint

namespace Obligations.Audit.BookReview
open ChoiceTiming ChoiceOfPerformance PerformanceTerm ChoiceCalendarOrder Consistency
variable {P : Type} [DecidableEq P]

variable (a : ChoiceOfPerformance.Alternative P) [DecidablePred a.available]
  (b : Assessment (History a) Unit)

def orderedValue (r : Reading) :=
  let h := b.history
  answer a h.limit h.start h.time h.calendar h.formed b.cut.day b.knownThrough.day h.events r

def accepts (sequenceKnown : Bool) (r : Reading) (x : Pick P) :=
  justified a b r x ∧ (sequenceKnown = true → x = orderedValue a b r)

theorem ordered_valid (r : Reading) (sequenceKnown : Bool) :
    accepts a b sequenceKnown r (orderedValue a b r) :=
  ⟨(justified_iff ..).mpr (present ..),fun _ => rfl⟩

def ambiguous (sequenceKnown : Bool) (r : Reading) :=
  !sequenceKnown && !(listFor a b r).all (· == orderedValue a b r)

theorem single (sequenceKnown : Bool) (r : Reading) :
    ambiguous a b sequenceKnown r = false ↔
      ∀ x, accepts a b sequenceKnown r x → x = orderedValue a b r := by
  cases sequenceKnown
  · simp [ambiguous,accepts,justified_iff,List.all_eq_true]
  · simp [ambiguous,accepts]

variable (scope : Assessment (History a) Unit → Prop)
  (ordered : Assessment (History a) Unit → Bool)

def withReading (r : Reading) :
    Model (History a) Unit Unit Unit (Pick P) (Pick P) where
  admissible := scope
  possible t o := accepts a t (ordered t) r o
  derives t _ _ x := accepts a t (ordered t) r x
  satisfies o _ x := x = o
  gap t _ := ambiguous a t (ordered t) r = true

theorem fixed_iff (r : Reading) :
    JointlyRealizable (withReading a scope ordered r) ↔
      ∀ t, scope t → ambiguous a t (ordered t) r = false := by
  constructor
  · intro ok t h
    obtain ⟨o,_,w⟩ := ok t h
    have eq : orderedValue a t r = o := w () () _ (ordered_valid ..)
    exact (single ..).mpr (fun x m => Eq.trans (w () () x m) eq.symm)
  · intro ok t h
    exact ⟨_,ordered_valid ..,fun _ _ x => (single ..).mp (ok t h) x⟩

theorem counterexamples :
    (¬ ∃ r, JointlyRealizable (withReading a scope ordered r)) ↔
      ∃ s t, scope s ∧ scope t ∧ ambiguous a s (ordered s) .declaration = true ∧
        ambiguous a t (ordered t) .retrospective = true := by
  constructor
  · intro no
    have bad (r) : ∃ t, scope t ∧ ambiguous a t (ordered t) r = true := by
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨r,(fixed_iff ..).mpr ?_⟩
      intro t h
      cases eq : ambiguous a t (ordered t) r
      · rfl
      · exact False.elim (none ⟨t,h,eq⟩)
    obtain ⟨s,h,u⟩ := bad .declaration
    obtain ⟨t,k,v⟩ := bad .retrospective
    exact ⟨s,t,h,k,u,v⟩
  · rintro ⟨s,t,h,k,u,v⟩ ⟨r,w⟩
    have all := (fixed_iff ..).mp w
    cases r
    · exact Bool.noConfusion (u.symm.trans (all s h))
    · exact Bool.noConfusion (v.symm.trans (all t k))

theorem with_order (r : Reading) :
    JointlyRealizable (withReading a scope (fun _ => true) r) :=
  (fixed_iff ..).mpr (fun _ _ => rfl)

end Obligations.Audit.BookReview
