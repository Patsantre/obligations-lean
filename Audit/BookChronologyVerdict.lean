import Audit.BookChronologyActual
namespace Obligations.Audit.BookChronology
open Surety Security Consistency Composition SuretyConsistency
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]
variable (f : RecoveryFile Id Party) (cut : Moment) (day : Nat)

open BookReadings

theorem single (amount : Nat) (t : State) (ok : t.2.1 ≤ t.2.2) (x : PaymentSplit)
    (s : Stages) (r : Profile)
    (exactRange : ∀ o, possible s r o ↔
      ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = sheet x n)
    (v : CreditorClaims Party) :
    decision f amount t = .ok v ↔ ∃ n, v = result f n ∧
      ∀ o, possible s r o ↔ o = sheet x n := by
  have le : lo amount t ≤ hi amount t := by unfold lo hi; omega
  constructor
  · intro h
    unfold decision at h
    split at h
    · rename_i e
      refine ⟨_,(Except.ok.inj h).symm,fun o => ?_⟩
      rw [exactRange]
      constructor
      · rintro ⟨n,⟨a,b⟩,rfl⟩
        rw [show n = lo amount t by omega]
      · exact fun eq => ⟨_,⟨Nat.le_refl _,le⟩,eq⟩
    split at h <;> contradiction
  rintro ⟨n,rfl,sole⟩
  have forced (m) (a : lo amount t ≤ m) (b : m ≤ hi amount t) : m = n := by
    have e := (sole (sheet x m)).mp ((exactRange _).mpr ⟨m,⟨a,b⟩,rfl⟩)
    exact Option.some.inj (congrFun e .surviving)
  have l := forced _ (Nat.le_refl _) le
  have u := forced _ le (Nat.le_refl _)
  rw [decision,if_pos (l.trans u.symm),l]

theorem multiple (amount : Nat) (t : State) (ok : t.2.1 ≤ t.2.2) (x : PaymentSplit)
    (s : Stages) (r : Profile)
    (exactRange : ∀ o, possible s r o ↔
      ∃ n, (lo amount t ≤ n ∧ n ≤ hi amount t) ∧ o = sheet x n) :
    (∃ err, decision f amount t = .error err) ↔
      ∃ u v, possible s r u ∧ possible s r v ∧ u .surviving ≠ v .surviving := by
  rw [error_exact f ⟨0,0⟩ 0 amount t ok,uncertain]
  constructor
  · intro h
    have le := Nat.le_of_lt h
    refine ⟨_,_,(exactRange _).mpr ⟨_,⟨Nat.le_refl _,le⟩,rfl⟩,
      (exactRange _).mpr ⟨_,⟨le,Nat.le_refl _⟩,rfl⟩,?_⟩
    exact fun e => (Nat.ne_of_lt h) (Option.some.inj e)
  rintro ⟨u,v,hu,hv,ne⟩
  obtain ⟨a,ha,rfl⟩ := (exactRange _).mp hu
  obtain ⟨b,hb,rfl⟩ := (exactRange _).mp hv
  have d : a ≠ b := by intro e; subst b; exact ne rfl
  omega

end Obligations.Audit.BookChronology
