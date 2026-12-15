import Audit.BookStartPresumption
namespace Obligations.Audit.BookStart
open ChoiceOfPerformance FacultativeTiming Consistency Composition

inductive Question (P : Type) where
  | demand (p : P)
  | extinguished
  | renewedClaimAfterAbandonment

inductive Rule where
  | right | payment

variable {P : Type} (f : Facultative P)
def stage (c : Course) (r : Policy) (day : Nat) :=
  if begun c r day then FacultativeStage.substituteBegunByDebtor else .nothingBegunAtDeadline

def model : Model Course Policy Rule (Question P) Bool State where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.due < a.cut.day
  possible a o := o = state a.history a.reading a.cut.day
  derives a rule q answer :=
    let c := a.history
    let day := a.cut.day
    match rule,q with
    | .right,.demand p => answer = true ↔ DemandUnder320_1 f (stage c a.reading day) p
    | .payment,.extinguished => answer = true ↔
      ∃ b k, c.start = some b ∧ c.credit = some k ∧
        (b ≤ c.due ∨ a.reading = .lateAllowed) ∧ k ≤ day
    | _,_ => False
  satisfies o q answer :=
    match q with
    | .demand p => answer = true ↔ o = .claimMain ∧ p = f.main
    | .extinguished => answer = true ↔ o = .discharged
    | .renewedClaimAfterAbandonment => True
  gap _ q := match q with
    | .renewedClaimAfterAbandonment => True
    | _ => False

theorem discharge_iff (c : Course) (r : Policy) (day : Nat) :
    state c r day = .discharged ↔ finished c r day = true := by
  cases x : begun c r day <;> cases y : c.credit.any (fun k => decide (k ≤ day)) <;>
    simp [state,finished,x,y] <;> split <;> simp

theorem joint : JointlyRealizable (model f) := by
  intro a valid
  refine ⟨_,rfl,?_⟩
  intro rule q ans h
  cases rule <;> cases q <;> try contradiction
  · have late : a.history.due < a.cut.day := valid.2
    simpa [model,stage,DemandUnder320_1,claim_iff,late] using h
  exact h.trans ((closed ..).symm.trans (discharge_iff ..).symm)

theorem no_substitute (c : Course) (r : Policy) (day : Nat) :
    ¬ (model f).satisfies (state c r day) (.demand f.substitute) true :=
  fun h => f.distinct ((h.mp rfl).2.symm)

theorem unified (a : Assessment Course Policy) (h : (model f).admissible a) (o : State) :
    Witness (model f) a o ↔ o = state a.history a.reading a.cut.day := by
  obtain ⟨x,v⟩ := joint f a h
  exact ⟨fun g => g.1,fun e => (e.trans (show x = _ from v.1).symm).symm ▸ v⟩

end Obligations.Audit.BookStart
