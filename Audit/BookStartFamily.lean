import Audit.BookStartModel
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

variable {P : Type} (f : Facultative P)
def checkAt (c : Course) (day : Nat) (r : Policy) : Assessment Course Policy :=
  ⟨c,⟨day,0⟩,⟨day,0⟩,r⟩

theorem admissible (c : Course) (day : Nat) (late : c.due < day) (r : Policy) :
    (model f).admissible (checkAt c day r) :=
  ⟨by simp [checkAt,Surety.Moment.before],late⟩

theorem common (c : Course) (day : Nat) (late : c.due < day) :
    (∃ o, ∀ r, Witness (model f) (checkAt c day r) o) ↔
      ¬ ∃ b, c.start = some b ∧ c.due < b ∧ b ≤ day := by
  rw [← divergence]
  constructor
  · rintro ⟨o,w⟩ bad
    exact bad (Eq.trans (Eq.symm (show o = state c .byDeadline day from (w .byDeadline).1))
      (show o = state c .lateAllowed day from (w .lateAllowed).1))
  intro e
  refine ⟨state c .byDeadline day,fun r => (unified _ _ (admissible f c day late r) _).mpr ?_⟩
  cases r
  · rfl
  exact Classical.byContradiction e

theorem uniform (casesIn : Course → Prop) :
    (∃ reply : Course → Nat → State, ∀ c, casesIn c → ∀ day, c.due < day → ∀ r,
      Witness (model f) (checkAt c day r) (reply c day)) ↔
      ∀ c, casesIn c → ∀ b, c.start = some b → b ≤ c.due := by
  constructor
  · rintro ⟨reply,h⟩ c mem b e
    by_cases timely : b ≤ c.due
    · exact timely
    have late := Nat.lt_of_not_ge timely
    exact False.elim ((common f c b late).mp ⟨reply c b,h c mem b late⟩ ⟨b,e,late,Nat.le_refl _⟩)
  intro h
  refine ⟨fun c day => state c .byDeadline day,fun c mem day late r => ?_⟩
  obtain ⟨o,w⟩ := (common f c day late).mpr (by
    rintro ⟨b,e,l,_⟩
    exact Nat.not_lt_of_ge (h c mem b e) l)
  have e : o = state c .byDeadline day := (w .byDeadline).1
  dsimp only
  rw [← e]
  exact w r

theorem separated (casesIn : Course → Prop) :
    ∃ reply : Course → Nat → Policy → State, ∀ c, casesIn c → ∀ day, c.due < day → ∀ r,
      Witness (model f) (checkAt c day r) (reply c day r) :=
  ⟨fun c day r => state c r day,fun c _ day late r => (unified _ _ (admissible f c day late r) _).mpr rfl⟩

end Obligations.Audit.BookStart
