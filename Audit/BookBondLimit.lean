import Audit.BookBondJoint
namespace Obligations.Audit.BookBond
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties Confusion
open Surety (Moment)
variable {P : Type}

variable [DecidableEq P] (b : Bond P) (cut : Moment) (d : Surety.DemandFacts)
  (o : BondPosition P)

theorem calculate (t : Surety.Terms String P) (debt : Surety.Debt String P)
    (day : Nat) (journal : List (Surety.Receipt String)) (n : Nat)
    (plain : debt.charges = {})
    (h : Except.mapError Issue.surety (t.amount day [debt] journal) = .ok n) :
    n ≤ debt.overduePrincipal ∧ ∀ k, t.totalPaymentLimit = some k → n ≤ k := by
  have eq : t.amount day [debt] journal = .ok n := by
    cases e : t.amount day [debt] journal <;> rw [e] at h
    · contradiction
    cases h; rfl
  exact ⟨Surety.principal_bound _ _ _ _ _ _ _ plain eq,fun k cap =>
    Nat.le_trans (Surety.withinAgreedLimit _ _ _ _ _ _ _ cap eq) (Nat.sub_le ..)⟩

theorem exposure (h : b.atTime cut d = .ok o) :
    o.coveredDue ≤ (if b.principal.dueDay < cut.day then o.principalBalance else 0) ∧
      ∀ limit, b.surety.totalPaymentLimit = some limit → o.coveredDue ≤ limit := by
  simp only [Bond.atTime,bind,Except.bind,pure,Except.pure,throw,MonadExceptOf.throw] at h
  repeat' first | split at h | contradiction
  all_goals cases h
  all_goals
    first | (rename_i result _ _; exact calculate _ _ _ _ _ (by rfl) result)
          | (rename_i result _ _ _; exact calculate _ _ _ _ _ (by rfl) result)

theorem accessory (h : b.atTime cut d = .ok o) (q : Query P Nat) (m : serves o .security q) :
    serves o .issuer ⟨q.claimant,issuer b,.perform o.principalBalance⟩ ∧
    0 < o.coveredDue ∧ o.coveredDue ≤ o.principalBalance ∧
    ∀ k, b.surety.totalPaymentLimit = some k → o.coveredDue ≤ k := by
  have z := read _ _ _ _ h
  obtain ⟨_,ne,pos,who,_⟩ := (serves_surety _ _ _ z _).mp m
  obtain ⟨le,cap⟩ := exposure _ _ _ _ h
  split at le
  · rename_i due
    exact ⟨(serves_issuer _ _ _ z _).mpr ⟨ne,due,by omega,who,rfl,rfl⟩,pos,le,cap⟩
  omega

theorem no_empty_security (h : b.atTime cut d = .ok o) :
    Nonempty (Present o) ↔ o.owner ≠ issuer b ∧ b.principal.dueDay < cut.day ∧
      0 < o.principalBalance := by
  have z := read _ _ _ _ h
  constructor
  · rintro ⟨⟨⟨k,x⟩,m⟩⟩
    cases k with
    | issuer =>
      obtain ⟨ne,due,pos,_⟩ := (primary _ _ _ z _).mp m
      exact ⟨ne,due,pos⟩
    | security =>
      obtain ⟨_,ne,pos,_⟩ := (security _ _ _ z _).mp m
      have le := (exposure _ _ _ _ h).1
      split at le
      · exact ⟨ne,by assumption,by omega⟩
      omega
  rintro ⟨ne,due,pos⟩
  exact ⟨⟨(.issuer,_),(primary _ _ _ z _).mpr ⟨ne,due,pos,rfl⟩⟩⟩

end Obligations.Audit.BookBond
