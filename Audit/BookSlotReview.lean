import Audit.BookSlotBridge
namespace Obligations.Audit.BookSlot
open ChoiceOfPerformance ChoiceTiming PerformanceTerm Consistency Composition

variable {P : Type} {a : ChoiceOfPerformance.Alternative P}

def beaten (xs : List (Entry a)) (x : Entry a) :=
  ∃ y ∈ xs, y.pick.day < x.pick.day ∨
    (y.pick.day = x.pick.day ∧ y.span.hi < x.span.lo)

theorem excluded_iff (xs : List (Entry a)) (x : Entry a) (m : x ∈ xs) :
    x ∉ winners xs ↔ beaten xs x := by
  rw [mem_winners]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    refine ⟨m,fun y n => ?_⟩
    have e : ¬ (y.pick.day < x.pick.day ∨
        (y.pick.day = x.pick.day ∧ y.span.hi < x.span.lo)) := fun b => no ⟨y,n,b⟩
    omega
  rintro ⟨y,n,b⟩ ⟨_,f⟩
  specialize f y n
  omega

def witnessAt (x : Entry a) (cut : Nat) (out : Option P) :=
  Witness (ChoiceConsistency.alternative P)
    (ElectionDeclaration.assessment a x.pick.priorStage x.pick.initiative
      x.pick.selected ⟨cut,0⟩ ⟨cut,0⟩) out

def robust (xs : List (Entry a)) (cut : Nat) (out : Option P) :=
  xs ≠ [] ∧ ∀ time, legalClock xs time → ∀ x, leads xs x time → witnessAt x cut out

theorem robust_iff (xs : List (Entry a)) (cut : Nat) (p : P) :
    robust xs cut (some p) ↔ xs ≠ [] ∧
      ∀ x ∈ xs, x.pick.selected ≠ p → beaten xs x := by
  constructor
  · rintro ⟨ne,all⟩
    refine ⟨ne,fun x m bad => (excluded_iff _ _ m).mp ?_⟩
    intro w
    obtain ⟨t,c,l⟩ := (possible ..).mp ((mem_winners ..).mp w)
    exact bad (Option.some.inj ((ChoiceCalendarOrder.declaration_exact ..).mp (all t c x l)).symm)
  rintro ⟨ne,h⟩
  refine ⟨ne,fun t c x l => (ChoiceCalendarOrder.declaration_exact ..).mpr ?_⟩
  have v := (mem_winners xs x).mpr ((possible ..).mpr ⟨t,c,l⟩)
  have e : x.pick.selected = p := Classical.byContradiction (fun bad =>
    (excluded_iff _ _ l.1).mpr (h x l.1 bad) v)
  exact congrArg some e.symm

theorem shared_answer (xs : List (Entry a)) (cut : Nat) (out : Option P) :
    robust xs cut out ↔ winners xs ≠ [] ∧ ∀ x ∈ winners xs, out = some x.pick.selected := by
  rw [Ne,empty_iff]
  constructor
  · rintro ⟨ne,all⟩
    refine ⟨ne,fun x m => ?_⟩
    obtain ⟨t,c,l⟩ := (possible ..).mp ((mem_winners ..).mp m)
    exact (ChoiceCalendarOrder.declaration_exact ..).mp (all t c x l)
  rintro ⟨ne,all⟩
  exact ⟨ne,fun t c x l => (ChoiceCalendarOrder.declaration_exact ..).mpr
    (all x ((mem_winners ..).mpr ((possible ..).mpr ⟨t,c,l⟩)))⟩

end Obligations.Audit.BookSlot
