import Audit.BookMatrixTests
namespace Obligations.Audit.BookJointBasis
open PluralObligation
variable {n m : Nat}

structure Side (α : Type) where
  statute : α
  clause : α
  business : α
  exception : α

structure File (α : Type) where
  whole : α
  debt : Side α
  claim : Side α

abbrev Fact := Option Bool

def agrees (q : Fact) (v : Bool) := q = none ∨ q = some v

def covers (q : Side Fact) (v : Side Bool) :=
  agrees q.statute v.statute ∧ agrees q.clause v.clause ∧
  agrees q.business v.business ∧ agrees q.exception v.exception

def grounds (w : Bool) (v : Side Bool) : Grounds :=
  ⟨v.statute || v.clause,w,v.business,v.exception⟩

def expand (q : Side Fact) (b : Bool) : Side Bool :=
  ⟨q.statute.getD b,q.clause.getD b,q.business.getD b,q.exception.getD (!b)⟩

def choose (r : Regime) := match r with
  | .several => false
  | .solidary => true

theorem bases (w : Bool) (v : Side Bool) :
    (grounds w v).regime = .solidary ↔
    w = true ∨ v.statute = true ∨ v.clause = true ∨
    (v.business = true ∧ v.exception = false) := by
  rcases v with ⟨a,b,c,d⟩
  cases w <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem completion (q : Side Fact) (b : Bool) : covers q (expand q b) := by
  have aux (x : Fact) (y : Bool) : agrees x (x.getD y) := by
    cases x <;> simp [agrees]
  exact ⟨aux _ _,aux _ _,aux _ _,aux _ _⟩

theorem extreme (w : Bool) (q : Side Fact) (v : Side Bool) (h : covers q v)
    (r : Regime) (e : (grounds w v).regime = r) :
    (grounds w (expand q (choose r))).regime = r := by
  have take (x : Fact) (y : Bool) (a : agrees x y) (z : Bool) (eq : y = z) :
      x.getD z = z := by
    rcases a with rfl|rfl <;> simp [eq]
  obtain ⟨a,b,c,d⟩ := h
  cases r
  · have neg : ¬ (grounds w v).regime = .solidary := by simp [e]
    rw [bases] at neg
    simp only [not_or] at neg
    suffices ¬ (grounds w (expand q false)).regime = .solidary by
      change (grounds w (expand q false)).regime = .several
      cases h' : (grounds w (expand q false)).regime <;> simp_all only [not_true_eq_false]
    rw [bases]
    simp only [not_or]
    obtain ⟨nw,na,nb,ncd⟩ := neg
    refine ⟨nw,?_,?_,?_⟩
    · simp [expand,take _ _ a false (by simp_all)]
    · simp [expand,take _ _ b false (by simp_all)]
    by_cases hc : v.business = true
    · simp [expand,take _ _ d true (by simp_all)]
    simp [expand,take _ _ c false (by simp_all)]
  · rw [bases] at e ⊢
    rcases e with hw|ha|hb|⟨hc,hd⟩
    · exact .inl hw
    · exact .inr (.inl (take _ _ a true ha))
    · exact .inr (.inr (.inl (take _ _ b true hb)))
    · exact .inr (.inr (.inr ⟨take _ _ c true hc,take _ _ d false hd⟩))

end Obligations.Audit.BookJointBasis
