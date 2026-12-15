import Audit.BookCapJoint
namespace Obligations.Audit.BookCap
open IndependentGuarantee IndependentGuarantee.GuarantorLiability
variable {K P : Type}

def assign : Nat → List Line → List Allocation
  | _,[] => []
  | room,x::xs => ⟨x,min (gross x) room⟩ :: assign (room - gross x) xs

theorem assigned (room : Nat) (xs : List Line) :
    (assign room xs).map Allocation.claim = xs ∧ capped (assign room xs) ∧
      total (assign room xs) = min room (demand xs) := by
  induction xs generalizing room with
  | nil => simp [assign,capped,total,demand]
  | cons x xs ih =>
    obtain ⟨a,b,c⟩ := ih (room - gross x)
    refine ⟨by simp [assign,a],?_,?_⟩
    · intro y h
      rw [assign] at h
      rcases List.mem_cons.mp h with e|m
      · subst y; exact Nat.min_le_left _ _
      exact b y m
    simp only [assign,total,c,demand]
    omega

theorem exists_all (room : Nat) (xs : List Line) :
    ∃ ys, ys.map Allocation.claim = xs ∧ clears room ys := by
  obtain ⟨a,b,c⟩ := assigned room xs
  exact ⟨_,a,(joint ..).mpr ⟨b,by rw [a,c]⟩⟩

theorem range_iff (room : Nat) (x : Line) (others : List Line) (n : Nat) :
    (∃ ys, ys.map Allocation.claim = others ∧ clears room (⟨x,n⟩::ys)) ↔
      min room (gross x + demand others) - demand others ≤ n ∧ n ≤ min room (gross x) := by
  constructor
  · rintro ⟨ys,e,h⟩
    obtain ⟨c,z⟩ := (joint ..).mp h
    have le : n ≤ gross x := c ⟨x,n⟩ (by simp)
    have bound := total_le ys (fun y m => c y (by simp [m]))
    rw [e] at bound
    simp only [total,List.map,e,demand] at z
    omega
  rintro ⟨l,u⟩
  let spare := min room (gross x + demand others) - n
  obtain ⟨a,b,c⟩ := assigned spare others
  refine ⟨_,a,(joint ..).mpr ⟨?_,?_⟩⟩
  · intro y m
    rcases List.mem_cons.mp m with e|h
    · subst y; simp; omega
    exact b y h
  simp only [total,c,List.map,a,demand]
  dsimp only [spare]
  omega

end Obligations.Audit.BookCap
