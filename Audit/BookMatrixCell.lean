import Audit.BookMatrixPlan
namespace Obligations.Audit.BookMatrix
open PluralObligation
variable {n m : Nat}

variable (r : Vector n) (c : Vector m) (i : Fin n) (j : Fin m)

theorem row_iff (eq : sumMembers n r = sumMembers m c) (v : Vector m) :
    (∃ x, realizes r c x ∧ x i = v) ↔ sumMembers m v = r i ∧ ∀ k, v k ≤ c k := by
  constructor
  · rintro ⟨x,⟨rows,cols⟩,rfl⟩
    refine ⟨rows i,fun k => ?_⟩
    rw [← cols k]
    exact le_total (fun l => x l k) i
  rintro ⟨amt,cap⟩
  have sub := minus c v cap
  have del := erase r i
  obtain ⟨x,rows,cols⟩ := (feasible (drop r i) (fun k => c k - v k)).mpr (by omega)
  refine ⟨fun l k => x l k + single i (v k) l,⟨?_,?_⟩,?_⟩
  · intro l
    by_cases h : l = i
    · subst l
      simp only [single,if_pos,plus,rows,drop,amt,Nat.zero_add]
    simpa [single,h,drop] using rows l
  · intro k
    rw [plus,cols,point,Nat.sub_add_cancel (cap k)]
  funext k
  have le := le_total (x i) k
  rw [rows] at le
  simp [drop] at le
  simp [single,le]

def allowed (k : Nat) :=
  k ≤ r i ∧ k ≤ c j ∧ r i + c j ≤ sumMembers n r + k

def target (k : Nat) : Vector m :=
  fun l => single j k l + fill m (drop c j) (r i-k) l

theorem target_spec (eq : sumMembers n r = sumMembers m c) (k : Nat) (ok : allowed r c i j k) :
    sumMembers m (target r c i j k) = r i ∧
    (∀ l, target r c i j k l ≤ c l) ∧ target r c i j k j = k := by
  obtain ⟨a,b,d⟩ := ok
  have e := erase c j
  obtain ⟨le,t⟩ := fill_spec (drop c j) (r i-k)
  have z := le j
  simp [drop] at z
  unfold target
  refine ⟨?_,?_,by simp [single,z]⟩
  · rw [plus,point,t]; omega
  intro l
  by_cases h : l = j
  · subst l; simp [single,z,b]
  simpa [single,drop,h] using le l

theorem cell_iff (eq : sumMembers n r = sumMembers m c) (k : Nat) :
    (∃ x, realizes r c x ∧ x i j = k) ↔ allowed r c i j k := by
  constructor
  · rintro ⟨x,h,rfl⟩
    obtain ⟨amt,cap⟩ := (row_iff r c i eq (x i)).mp ⟨x,h,rfl⟩
    have le := le_total (x i) j
    have sub := minus c (x i) cap
    have low := le_total (fun k => c k - x i k) j
    specialize cap j
    unfold allowed
    omega
  intro ok
  obtain ⟨s,v,e⟩ := target_spec r c i j eq k ok
  obtain ⟨x,h,g⟩ := (row_iff r c i eq _).mpr ⟨s,v⟩
  exact ⟨x,h,by rw [g,e]⟩

theorem unique_cell (eq : sumMembers n r = sumMembers m c) :
    (∀ x y, realizes r c x → realizes r c y → x i j = y i j) ↔
      r i = 0 ∨ c j = 0 ∨ r i = sumMembers n r ∨ c j = sumMembers m c := by
  have a := le_total r i
  have b := le_total c j
  constructor
  · intro all
    obtain ⟨x,h,l⟩ := (cell_iff r c i j eq (r i + c j - sumMembers n r)).mpr (by unfold allowed; omega)
    obtain ⟨y,g,u⟩ := (cell_iff r c i j eq (min (r i) (c j))).mpr (by unfold allowed; omega)
    have := all x y h g
    omega
  intro q x y h g
  have l := (cell_iff r c i j eq _).mp ⟨x,h,rfl⟩
  have u := (cell_iff r c i j eq _).mp ⟨y,g,rfl⟩
  unfold allowed at l u
  omega

def concentrated (v : Vector n) := ∀ i, v i = 0 ∨ v i = sumMembers n v

theorem unique_plan (eq : sumMembers n r = sumMembers m c) :
    (∀ x y, realizes r c x → realizes r c y → x = y) ↔ concentrated r ∨ concentrated c := by
  constructor
  · intro all
    by_cases h : concentrated r
    · exact .inl h
    right
    intro l
    apply Classical.byContradiction
    intro bad
    apply h
    intro k
    have d := (unique_cell r c k l eq).mp (fun x y hx hy => by rw [all x y hx hy])
    omega
  intro h x y hx hy
  funext k l
  apply (unique_cell r c k l eq).mpr _ x y hx hy
  rcases h with g|g
  · specialize g k; omega
  specialize g l; omega

end Obligations.Audit.BookMatrix
