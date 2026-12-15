import Audit.BookFindingPair
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation
def unchanged : Except Issue Finding → Except Issue Finding → Prop
  | .error a, .error b => a = b
  | .ok a, .ok b => a.knownAt = b.knownAt ∧ same a b
  | _, _ => False

theorem invariant {xs ys : List Finding} (eq : equivalent xs ys) (t : Moment) :
    unchanged (actual xs t) (actual ys t) := by
  have h : equivalent (visible xs t) (visible ys t) :=
    ⟨filterCovers eq.1 t,filterCovers eq.2 t⟩
  rcases casesAt xs t with ⟨l,e⟩ | ⟨a,m,⟨e,_⟩|⟨e,_⟩⟩
  · have empty : visible ys t = [] := by
      cases g : visible ys t with
      | nil => rfl
      | cons b bs =>
        obtain ⟨_,n,_⟩ := h.2 b (by rw [g];exact .head _)
        rw [l] at n
        cases n
    rw [e,(absent ys t).mpr empty]
    exact rfl
  · obtain ⟨b,n,eqt,s⟩ := liftRecent h a m
    rcases casesAt ys t with ⟨l,_⟩|⟨y,p,⟨u,d⟩|⟨u,_⟩⟩
    · have g := n.1
      rw [l] at g
      cases g
    · rw [e,u]
      exact ⟨eqt.symm.trans (recent_eq n p),transitive s (d b n.1 y p.1 (recent_eq n p) rfl)⟩
    have bad := (clash_iff xs t).mpr (liftClash ⟨h.2,h.1⟩ ((clash_iff ys t).mp u))
    rw [e] at bad
    cases bad
  have bad := (clash_iff ys t).mpr (liftClash h ((clash_iff xs t).mp e))
  rw [e,bad]
  exact rfl

theorem repeatEntry (xs : List Finding) (a b : Finding) (m : a ∈ xs)
    (timeEq : b.knownAt = a.knownAt) (s : same a b) (t : Moment) :
    unchanged (actual xs t) (actual (b :: xs) t) := by
  apply invariant
  refine ⟨fun f hf => ⟨f,.tail _ hf,rfl,reflexive _⟩,?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl|h
  · exact ⟨a,m,timeEq.symm,symmetric s⟩
  exact ⟨f,h,rfl,reflexive _⟩

end Obligations.Audit.BookFinding
