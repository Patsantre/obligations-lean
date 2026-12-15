import Audit.BookRevisitOptions
namespace Obligations.Audit.BookRevisit
open IndependentGuarantee.Variation ReturnCapacity ReturnRegister
open BookPayers (Slice extract completes)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {K : Type} [DecidableEq K]
variable (ls : List (RecoveryLine K)) (old new : List (Row K))
variable (lock : K → Bool) (ps qs : List (Posting K))

def retain (i : K) (k : K) := lock k || decide (k = i)
def mustChange (i : K) :=
  check ls new lock ps && !check ls new (retain lock i) ps

theorem protect_iff (i : K) :
    preserves (retain lock i) ps qs ↔ preserves lock ps qs ∧ extract i ps = extract i qs := by
  constructor
  · intro h
    exact ⟨fun k yes => h k (by simp [retain,yes]),h i (by simp [retain])⟩
  rintro ⟨h,e⟩ k yes
  simp [retain] at yes
  rcases yes with y|rfl
  · exact h k y
  exact e

theorem must_iff (h : refines old new) (ok : Legal ls old ps) (i : K) :
    mustChange ls new lock ps i = true ↔
      established ls new lock ps (fun _ => True) (fun q => extract i ps ≠ extract i q) := by
  rw [mustChange,Bool.and_eq_true,
    check_iff _ _ _ _ _ h ok]
  have iff : check ls new (retain lock i) ps = false ↔ ¬possible ls new (retain lock i) ps := by
    rw [←check_iff _ _ _ _ _ h ok];cases check ls new (retain lock i) ps <;> simp
  have neg (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  rw [neg,iff]
  constructor
  · rintro ⟨⟨r,l,p⟩,no⟩
    exact ⟨⟨r,l,p,trivial⟩,fun q a e => no ⟨q,a.1,(protect_iff ..).mpr ⟨a.2.1,e⟩⟩⟩
  rintro ⟨⟨r,l,p,_⟩,all⟩
  refine ⟨⟨r,l,p⟩,?_⟩
  rintro ⟨q,good,k⟩
  have e := (protect_iff ..).mp k
  exact all q ⟨good,e.1,trivial⟩ e.2

end Obligations.Audit.BookRevisit
