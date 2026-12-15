import Audit.BookFindingDecision
namespace Obligations.Audit.BookFinding
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open IndependentGuarantee.Variation
def clash (xs : List Finding) :=
  ∃ a b, recent xs a ∧ recent xs b ∧ ¬ same a b

theorem clash_iff (fs : List Finding) (t : Moment) :
    actual fs t = .error .conflictingEvidence ↔ clash (visible fs t) := by
  rcases casesAt fs t with ⟨h,e⟩|⟨z,h,⟨e,c⟩|⟨e,c⟩⟩
  · rw [h,e]
    simp [clash,recent]
  · constructor
    · rw [e];intro a;cases a
    rintro ⟨a,b,g,k,ne⟩
    exact (ne (c a g.1 b k.1 (recent_eq g h) (recent_eq k h))).elim
  refine iff_of_true e ?_
  apply Classical.byContradiction
  intro clear
  apply c
  intro a ha b hb ta tb
  have most (i : Finding) (m : i ∈ visible fs t) (eq : i.knownAt = z.knownAt) :
      recent (visible fs t) i := ⟨m,fun j hj => eq.symm ▸ h.2 j hj⟩
  exact Classical.byContradiction fun ne => clear ⟨a,b,most a ha ta,most b hb tb,ne⟩

def covers (xs ys : List Finding) :=
  ∀ a ∈ xs, ∃ b ∈ ys, b.knownAt = a.knownAt ∧ same a b

def equivalent (xs ys : List Finding) := covers xs ys ∧ covers ys xs

theorem filterCovers {xs ys : List Finding} (h : covers xs ys) (t : Moment) :
    covers (visible xs t) (visible ys t) := by
  intro a ha
  obtain ⟨m,n⟩ := (visible_iff ..).mp ha
  obtain ⟨b,hb,eq,s⟩ := h a m
  exact ⟨b,(visible_iff ..).mpr ⟨hb,eq.symm ▸ n⟩,eq,s⟩

theorem liftRecent {xs ys : List Finding} (h : equivalent xs ys) (a : Finding) (m : recent xs a) :
    ∃ b, recent ys b ∧ b.knownAt = a.knownAt ∧ same a b := by
  obtain ⟨b,n,e,s⟩ := h.1 a m.1
  refine ⟨b,⟨n,?_⟩,e,s⟩
  intro c hc
  obtain ⟨d,g,t,_⟩ := h.2 c hc
  rw [←t,e]
  exact m.2 d g

theorem liftClash {xs ys : List Finding} (h : equivalent xs ys) : clash xs → clash ys := by
  rintro ⟨a,b,ma,mb,ne⟩
  obtain ⟨x,mx,_,u⟩ := liftRecent h a ma
  obtain ⟨y,my,_,v⟩ := liftRecent h b mb
  exact ⟨x,y,mx,my,fun eq => ne (transitive u (transitive eq (symmetric v)))⟩

end Obligations.Audit.BookFinding
