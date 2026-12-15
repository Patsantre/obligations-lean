import Audit.BookSharedMatrixPlan
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation Consistency Composition
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n m : Nat}

variable (r : Vector n) (c : Vector m) (ps : List (Matrix n m))
def freeRows := net r (debits (peak ps))
def freeCols := net c (receipts (peak ps))

theorem rebuild (l : Matrix n m) (h : fits r c (peak ps) l) :
    common r c ps (add (peak ps) l) := by
  have v : model.admissible (review r c (peak ps)) := (posting_iff ..).mp ⟨l,h⟩
  exact (commonExact ..).mpr ⟨l,(witness_iff _ v _).mpr h,rfl⟩

theorem cell (v : valid r c ps) (i : Fin n) (j : Fin m) (k : Nat) :
    (∃ x, common r c ps x ∧ x i j = k) ↔
      peak ps i j ≤ k ∧ allowed (freeRows r ps) (freeCols c ps) i j (k-peak ps i j) := by
  unfold freeRows freeCols
  rw [← exposure _ _ _ v.1 v.2]
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨l,w,rfl⟩ := (commonExact ..).mp h
    exact ⟨Nat.le_add_right ..,l,w.1,by unfold add;omega⟩
  rintro ⟨le,l,h,e⟩
  exact ⟨_,rebuild r c ps l h,by simp [add,e,Nat.add_sub_of_le le]⟩

theorem leftAt (v : valid r c ps) (p : Matrix n m) (mem : p ∈ ps)
    (i : Fin n) (j : Fin m) (k : Nat) :
    (∃ x, common r c ps x ∧ diff x p i j = k) ↔
      peak ps i j ≤ p i j + k ∧
      allowed (freeRows r ps) (freeCols c ps) i j (p i j + k - peak ps i j) := by
  rw [← cell r c ps v]
  constructor
  · rintro ⟨x,h,rfl⟩
    have le := ((singleExact ..).mp (h.2 p mem)).2 i j
    exact ⟨x,h,(Nat.add_sub_of_le le).symm⟩
  rintro ⟨x,h,e⟩
  exact ⟨x,h,by unfold diff;rw [e];omega⟩

theorem unique (v : valid r c ps) :
    (∀ x y, common r c ps x → common r c ps y → x = y) ↔
      concentrated (freeRows r ps) ∨ concentrated (freeCols c ps) := by
  have eq := same_remaining _ _ _ v.1 v.2
  unfold freeRows freeCols
  rw [← unique_plan _ _ eq]
  constructor
  · intro h l t a b
    have e := h _ _ (rebuild r c ps l ((remainder ..).mpr ⟨v.2,a⟩))
      (rebuild r c ps t ((remainder ..).mpr ⟨v.2,b⟩))
    funext i j
    exact Nat.add_left_cancel (congrFun (congrFun e i) j)
  intro h x y a b
  obtain ⟨l,w,rfl⟩ := (commonExact ..).mp a
  obtain ⟨t,u,rfl⟩ := (commonExact ..).mp b
  have e := h l t ((remainder ..).mp w.1).2 ((remainder ..).mp u.1).2
  rw [e]

end Obligations.Audit.BookSharedMatrix
