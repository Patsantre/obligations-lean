import Audit.BookPartRegisterTests
namespace Obligations.Audit.BookPartRegister
open PartialPerformance PartialPerformanceConsistency BookTerms
open Consistency Composition
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem traces (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy)
    (h : sameAt n a p b q) : trace a p n = trace b q n := by
  funext ss
  induction ss generalizing n with
  | nil => rfl
  | cons s ss ih =>
    have le : remaining n s ≤ n := Nat.sub_le _ _
    simp only [trace,h n (Nat.le_refl _),ih _ (fun m k => h m (Nat.le_trans k le))]

theorem twoSteps (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy) :
    (∀ ss : List Step, ss.length ≤ 2 → trace a p n ss = trace b q n ss) ↔
      sameAt n a p b q := by
  refine ⟨?_,fun h ss _ => congrFun (traces _ _ _ _ _ h) ss⟩
  intro tests m le k safe
  let first : Step := ⟨n-m,true,false⟩
  have e : remaining n first = m := by simp [remaining,credit,taken,first]; omega
  have t := tests [first,⟨k,false,safe⟩] (Nat.le_refl 2)
  simp only [trace,List.cons.injEq,Prod.mk.injEq,e] at t
  exact t.2.1.1

theorem finiteExact (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy) :
    trace a p n = trace b q n ↔ matchesAll n a p b q = true := by
  rw [matchesExact]
  exact ⟨fun eq => (twoSteps ..).mp (fun ss _ => congrFun eq ss),traces n a p b q⟩

def rejects (s : Step) (z : Finding) := s.accepted = false ∧ z = .must

theorem optional (d : Division) (a : Bool) (p : Policy) (n k : Nat) :
    evaluate (enabled d a) p n k true = .may true ↔
      advisable d (rule a p) ⟨n,k⟩ true ∧
      ¬ (assessed d (rule a p)).MustAccept ⟨n,k⟩ := by
  rw [eq_comm,← evaluateExact,justified]
  constructor
  · intro h
    have adv := h.2.mp rfl
    exact ⟨adv,(voluntary _ _ _ adv).2⟩
  exact fun h => ⟨h.1.1,iff_of_true rfl h.1⟩

end Obligations.Audit.BookPartRegister
