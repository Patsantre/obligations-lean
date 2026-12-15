import Audit.BookDispatchStable
namespace Obligations.Audit.BookDispatch
open IndependentGuarantee IndependentGuarantee.Commencement
open Surety (Moment)
variable {K P : Type}

def orderAt (s : Stamp) (n : Nat) : Moment := ⟨s.day,s.ordinal.getD n⟩

def strict (s t : Stamp) : Except Commencement.Issue Bool :=
  if s.day = t.day ∧ s.ordinal = none ∧ t.ordinal = none then .error .orderUnknown
  else s.reached (.forEvent t.day t.ordinal)

theorem precise (s t : Stamp) (b : Bool) :
    strict s t = .ok b ↔ ∀ i j, decide (le (orderAt s i) (orderAt t j)) = b := by
  obtain ⟨d,x⟩ := s
  obtain ⟨e,y⟩ := t
  by_cases same : d = e
  case neg =>
    cases x <;> cases y <;> simp [strict,Stamp.reached,When.forEvent,When.day,same,orderAt,le]
  subst e
  cases x with
  | none =>
    cases y with
    | none =>
      simp [strict,le,orderAt]
      cases b
      · exact ⟨0,1,by decide⟩
      exact ⟨1,0,by decide⟩
    | some m =>
      simp [strict,le,orderAt,Stamp.reached,When.forEvent,When.day]
      cases b
      · exact ⟨m,by simp⟩
      exact ⟨m+1,by simp⟩
  | some n =>
    cases y with
    | some m => simp [strict,le,orderAt,Stamp.reached,When.forEvent,When.day]
    | none =>
      cases n with
      | zero => simp [strict,le,orderAt,Stamp.reached,When.forEvent,When.day]
      | succ n =>
        simp [strict,le,orderAt,Stamp.reached,When.forEvent,When.day]
        cases b
        · exact ⟨n+1,by simp⟩
        exact ⟨0,by simp⟩

end Obligations.Audit.BookDispatch
