import Audit.BookJointBasisFacts
namespace Obligations.Audit.BookJointBasis
open PluralObligation
variable {n m : Nat}

def consistent (q : File Fact) (v : File Bool) :=
  agrees q.whole v.whole ∧ covers q.debt v.debt ∧ covers q.claim v.claim

def result (v : File Bool) :=
  ((grounds v.whole v.debt).regime,(grounds v.whole v.claim).regime)

def candidate (q : File Fact) (a b : Regime) : File Bool :=
  ⟨q.whole.getD (choose a && choose b),expand q.debt (choose a),expand q.claim (choose b)⟩

def possible (q : File Fact) (a b : Regime) :=
  ∃ v, consistent q v ∧ result v = (a,b)

theorem respects (q : File Fact) (a b : Regime) : consistent q (candidate q a b) := by
  refine ⟨?_,completion _ _,completion _ _⟩
  simp only [candidate,agrees]
  cases q.whole <;> simp

theorem attainable (q : File Fact) (a b : Regime) :
    possible q a b ↔ result (candidate q a b) = (a,b) := by
  refine ⟨?_,fun h => ⟨_,respects q a b,h⟩⟩
  rintro ⟨v,⟨w,d,c⟩,e⟩
  obtain ⟨ha,hb⟩ := Prod.mk.inj e
  have x := extreme v.whole q.debt v.debt d a ha
  have y := extreme v.whole q.claim v.claim c b hb
  by_cases hw : q.whole.getD (choose a && choose b) = v.whole
  · simp only [result,candidate,hw,x,y]
  have no : q.whole = none := w.resolve_right (fun k => hw (by simp [k]))
  rw [no] at hw
  change (choose a && choose b) ≠ v.whole at hw
  cases h : v.whole
  · rw [h] at hw
    cases a <;> cases b <;> simp [choose] at hw
    simp [result,candidate,no,choose,grounds,Grounds.regime]
  · have u := (bases _ v.debt).mpr (.inl h)
    have z := (bases _ v.claim).mpr (.inl h)
    rw [← ha,← hb,u,z,h] at hw
    exact False.elim (hw rfl)

theorem exists_regime (q : File Fact) : ∃ a b, possible q a b := by
  let v := candidate q .several .several
  exact ⟨(result v).1,(result v).2,v,respects _ _ _,rfl⟩

theorem whole_only (q : File Fact) (h : q.whole = some true) (a b : Regime) :
    possible q a b ↔ a = .solidary ∧ b = .solidary := by
  rw [attainable]
  simp [candidate,result,h,grounds,Grounds.regime,eq_comm]

end Obligations.Audit.BookJointBasis
