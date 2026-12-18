import Wide
import Narrow

/-! Проценты P219. Независимые условия в сотых единицы без округления.
Оплата не может выйти за пределы первой сотни в примере Б.5. -/
namespace Ledger.Interest
open Allocation Narrow
set_option autoImplicit false
set_option maxHeartbeats 6000000

def Possible (tag : Nat) (business : Bool) := tag = 2 ∨ tag = bit business

theorem both_bools (P : Bool → Prop) : (∃ b, P b) ↔ P false ∨ P true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

theorem for_bools (P : Bool → Prop) : (∀ b, P b) ↔ P false ∧ P true :=
  ⟨fun h => ⟨h false,h true⟩,fun h b => by cases b; exact h.1; exact h.2⟩

theorem all_versions (tag : Nat) (ok : tag ≤ 2) (f : Bool → Menu) (r : Row) :
    Licensed (refineFact tag f) r ↔ ∃ b, Possible tag b ∧ Licensed (f b) r := by
  have casesTag : tag = 0 ∨ tag = 1 ∨ tag = 2 := by omega
  rcases casesTag with e|e|e <;> subst tag <;>
    simp [refineFact,join_iff,both_bools,Possible,bit]

def Increment (applies day paid : Nat) (b : Bool) :=
  put (on applies && before day 4 && b) (100-paid)
def Leaf (a tag d p : Nat) (b : Bool) :=
  rule [due (on a) tag,share (20000+Increment a d p b) 100,pay 1 p]

def Complete (a tag d p : Nat) :=
  3 ≤ d ∧ d ≤ 4 ∧ p ≤ 100 ∧ ∀ b, Possible tag b → (Increment a d p b)%100 = 0

theorem exact_check (a tag d p : Nat) (ok : tag ≤ 2) :
    (∀ b, Possible tag b → (Increment a d p b)%100 = 0) ↔
      (tag = 0 ∨ a ≠ 1 ∨ 4 ≤ d ∨ (100-p)%100 = 0) := by
  by_cases hz : a = 1 <;> by_cases he : d < 4 <;>
    simp [for_bools,Possible,Increment,bit,put,on,before,hz,he] <;> omega

theorem precision (t : Time) (a tag d p : Nat) (ok : tag ≤ 2) :
    admissible (factsP219 t a tag d p askP219) = true ↔ Complete a tag d p := by
  simp only [factsP219,Complete,exact_check _ _ _ _ ok]
  split
  · rename_i h
    simp [between] at h
    simp [halt,admissible];omega
  · rename_i h
    simp [between] at h
    split
    · rename_i k
      simp [before] at k
      simp [halt,admissible];omega
    · rename_i k
      simp [before] at k
      split
      · rename_i l
        simp [on,before] at l
        simp [halt,admissible];omega
      · rename_i l
        simp [on,before] at l
        simp [openCase,admissible];omega

def Equations (a tag d p : Nat) (b : Bool) (r : Row) : Prop :=
  ∃ charge remain, r = [if a = 1 then tag else 0,charge,remain] ∧
    remain + p = charge ∧ charge * 100 = 20000 + Increment a d p b

theorem leaf_iff (a tag d p : Nat) (b : Bool) (payok : p ≤ 100)
    (precise : Increment a d p b % 100 = 0) (r : Row) :
    Licensed (Leaf a tag d p b) r ↔ Equations a tag d p b r := by
  unfold Leaf
  rw [singleton_iff]
  let n := Increment a d p b
  have rounded : n % 100 = 0 := precise
  change r = [min tag (put (on a) tag),(20000+n)/100,((20000+n)/100)-p] ↔ _
  have hflag : min tag (put (on a) tag) = (if a = 1 then tag else 0) := by
    by_cases ha : a = 1 <;> simp [put,on,ha]
  rw [hflag]
  change r = _ ↔ ∃ x y, r = [_,x,y] ∧ y + p = x ∧ x * 100 = 20000 + n
  constructor
  · rintro rfl
    exact ⟨_,_,rfl,by omega,by omega⟩
  · rintro ⟨x,y,rfl,ha,hb⟩
    have hx : x = (20000+n)/100 := by omega
    have hy : y = (20000+n)/100-p := by omega
    rw [hx,hy]

theorem applied219 (t : Time) (a tag d p : Nat) (ht : tag ≤ 2)
    (hc : Complete a tag d p) (s : Sheet) :
    accepts (factsP219 t a tag d p askP219) s = true ↔
      ∀ r, r ∈ s ↔ ∃ b, Possible tag b ∧ Equations a tag d p b r := by
  have ok := (precision t a tag d p ht).mpr hc
  have h : factsP219 t a tag d p askP219 =
      openCase (refineFact tag (Leaf a tag d p)) askP219 := by
    simp only [factsP219] at ok ⊢
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split <;> try contradiction
    rfl
  rw [h]
  simp only [openCase,accepts,criterion,Exact,all_versions tag ht]
  have e (r : Row) : (∃ b, Possible tag b ∧ Licensed (Leaf a tag d p b) r) ↔
      ∃ b, Possible tag b ∧ Equations a tag d p b r := by
    constructor
    · rintro ⟨b,hb,lic⟩
      exact ⟨b,hb,(leaf_iff a tag d p b hc.2.2.1 (hc.2.2.2 b hb) r).mp lic⟩
    · rintro ⟨b,hb,lic⟩
      exact ⟨b,hb,(leaf_iff a tag d p b hc.2.2.1 (hc.2.2.2 b hb) r).mpr lic⟩
  simp only [e]

theorem gate219 (a tag d p : Nat) (ha : a ≤ 1) (ht : tag ≤ 2) :
    expanded219 [1,4,0,4,0,0,a,tag,d,p] =
      factsP219 ⟨4,0,4,0,0⟩ a tag d p askP219 := by
  simp [expanded219,judgeP219,show ¬a > 1 by omega,show ¬tag > 2 by omega]

theorem deadline :
    let beforeCut := expanded219 [1,4,0,4,0,0,1,2,3,0]
    let atCut := expanded219 [1,4,0,4,0,0,1,2,4,0]
    let only := [[2,200,200]]
    let both := [[2,201,201],[2,200,200]]
    answer beforeCut both = some .divided ∧ accepts beforeCut only = false ∧
    answer atCut only = some (readOne 200) ∧ accepts atCut both = false ∧
    answer (expanded219 [1,4,0,4,0,0,1,2,3,100]) [[2,200,100]] = some (readOne 100) ∧
    admissible (expanded219 [1,4,0,4,0,0,1,2,3,99]) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Ledger.Interest
