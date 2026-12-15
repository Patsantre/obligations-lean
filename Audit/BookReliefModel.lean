import Audit.BookReliefHistory
namespace Obligations.Audit.BookRelief
open BookElection Consistency Composition
variable {P : Type} (f : File P)
structure Inputs (f : File P) where
  journal : Journal f
  credit : Credit f
  hearing : Hearing f
  award : PerformanceInKind.CourtRecord (BookElection.hearing f hearing)

abbrev Check := State → Prop

def model : Model (Inputs f) Unit Unit Nat Check (Branch × (Nat → State)) where
  admissible a := a.knownThrough.before a.cut = false ∧ a.history.hearing.day ≤ a.cut.day ∧
    timely f a.history.journal
  possible a o := let i := a.history
    ∀ d, i.hearing.day ≤ d → d ≤ a.cut.day →
      localResult f i.journal i.credit i.hearing i.award o.1 d (o.2 d)
  derives a _ d test := let i := a.history
    i.hearing.day ≤ d ∧ d ≤ a.cut.day ∧
    ∀ s, candidate f i.journal s → test (state f i.credit i.hearing i.award s d)
  satisfies o d test := test (o.2 d)
  gap a d := let i := a.history
    i.hearing.day ≤ d ∧ d ≤ a.cut.day ∧
    ∃ s t, candidate f i.journal s ∧ candidate f i.journal t ∧
      state f i.credit i.hearing i.award s d ≠ state f i.credit i.hearing i.award t d

variable (a : Assessment (Inputs f) Unit)

theorem exact_paths (after : a.history.hearing.day ≤ a.cut.day)
    (s : Branch) (path : Nat → State) :
    Witness (model f) a (s,path) ↔
      candidate f a.history.journal s ∧
      ∀ d, a.history.hearing.day ≤ d → d ≤ a.cut.day →
        path d = state f a.history.credit a.history.hearing a.history.award s d := by
  constructor
  · intro w
    have read (d) (lo : a.history.hearing.day ≤ d) (hi : d ≤ a.cut.day) :=
      (local_exact _ _ _ _ _ s d lo (path d)).mp (w.1 d lo hi)
    exact ⟨(read _ after (Nat.le_refl _)).1,fun d lo hi => (read d lo hi).2⟩
  · rintro ⟨ok,eq⟩
    refine ⟨fun d lo hi => (local_exact _ _ _ _ _ _ d lo _).mpr ⟨ok,eq d lo hi⟩,?_⟩
    rintro _ d test ⟨lo,hi,all⟩
    change test (path d)
    rw [eq d lo hi]
    exact all s ok

theorem realizable : JointlyRealizable (model f) := by
  intro b ok
  obtain ⟨s,chosen⟩ := (first_iff ..).mpr ok.2.2
  exact ⟨(s,state f b.history.credit b.history.hearing b.history.award s),
    (exact_paths f b ok.2.1 s _).mpr ⟨chosen,fun _ _ _ => rfl⟩⟩

theorem gap_iff (d : Nat) :
    (model f).gap a d ↔
    a.history.hearing.day ≤ d ∧ d ≤ a.cut.day ∧
    ∃ x y, Witness (model f) a x ∧ Witness (model f) a y ∧ x.2 d ≠ y.2 d := by
  constructor
  · rintro ⟨lo,hi,s,t,cs,ct,diff⟩
    let run := state f a.history.credit a.history.hearing a.history.award
    have sound := exact_paths f a (Nat.le_trans lo hi)
    exact ⟨lo,hi,(s,run s),(t,run t),(sound ..).mpr ⟨cs,fun _ _ _ => rfl⟩,
      (sound ..).mpr ⟨ct,fun _ _ _ => rfl⟩,diff⟩
  · rintro ⟨lo,hi,⟨s,x⟩,⟨t,y⟩,u,v,diff⟩
    have sound := exact_paths f a (Nat.le_trans lo hi)
    obtain ⟨cs,ex⟩ := (sound ..).mp u
    obtain ⟨ct,ey⟩ := (sound ..).mp v
    exact ⟨lo,hi,s,t,cs,ct,fun eq => diff ((ex d lo hi).trans (eq.trans (ey d lo hi).symm))⟩

end Obligations.Audit.BookRelief
