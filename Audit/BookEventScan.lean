import Audit.BookOverlapOrigin
namespace Obligations.Audit.BookFill.Events
open Consistency Composition BookReadings BookChronology Identity
open Surety Security
variable {Id P I : Type} [DecidableEq Id] [DecidableEq P] {r : Profile}

variable (f : RecoveryFile Id P) (cut : Moment) (day : Nat)

def relevant (s : Filing Id P) :=
  s.debt = f.loan.id ∧ s.undertaking = f.terms.id ∧ ¬ cut.before s.atTime = true

def floorOf (s : Filing Id P) :=
  ((scan f cut day [s] ⟨0,0,0⟩).toOption.getD ⟨0,0,0⟩).2.1

theorem step_floor (s : Filing Id P) (a : State) :
    ∃ b, step f cut day s a = .ok (.yield b) ∧
      b.2.1 = max a.2.1 (floorOf f cut day s) ∧ (¬ relevant f cut s → b.2.1 = a.2.1) := by
  unfold floorOf scan
  rw [List.forIn_cons]
  unfold step
  dsimp only
  split
  · exact ⟨_,rfl,(Nat.max_zero _).symm,fun _ => rfl⟩
  next ok =>
    have rel : relevant f cut s := by
      simp only [Bool.or_eq_true, bne_iff_ne, postedInstallments, not_or] at ok
      exact ⟨Classical.byContradiction ok.1.1.1.1.1.1.1,Classical.byContradiction ok.1.1.1.1.1.1.2,ok.1.1.2⟩
    split
    · exact ⟨_,rfl,(Nat.max_zero _).symm,fun _ => rfl⟩
    refine ⟨_,rfl,?_,fun bad => False.elim (bad rel)⟩
    change max _ _ = max _ (max 0 _)
    rw [Nat.zero_max]

theorem scan_bound (xs : Lawsuits Id P) (a b : State) (run : scan f cut day xs a = .ok b) (n : Nat) :
    b.2.1 ≤ n ↔ a.2.1 ≤ n ∧ ∀ s ∈ xs, relevant f cut s → floorOf f cut day s ≤ n := by
  induction xs generalizing a with
  | nil =>
    have eq : a = b := Except.ok.inj run
    subst b
    simp
  | cons s xs ih =>
    obtain ⟨c,next,eq,skip⟩ := step_floor f cut day s a
    unfold scan at run
    rw [List.forIn_cons,next] at run
    rw [ih c run]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨le,rest⟩
      rw [eq] at le
      refine ⟨(Nat.max_le.mp le).1,?_⟩
      rintro x (rfl | hit) rel
      · exact (Nat.max_le.mp le).2
      exact rest x hit rel
    rintro ⟨le,all⟩
    refine ⟨?_,fun x h => all x (.inr h)⟩
    by_cases h : relevant f cut s
    · rw [eq]
      exact Nat.max_le.mpr ⟨le,all s (.inl rfl) h⟩
    rw [skip h]
    exact le

end Obligations.Audit.BookFill.Events
