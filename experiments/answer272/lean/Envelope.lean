import Boundaries
import BoundProof
import InterestProof
import Timing
import SuccessionCases

/-! Область задания в терминах фактов. Доказательство работает для
любого сырого вектора, в том числе за пределами испытанных файлов.
Существование результата не входит в предикат области. -/
namespace Ledger.Audit
set_option autoImplicit false
set_option maxHeartbeats 4000000

abbrev Area := Facts → Prop
def LivesOn (k : Guard) (d : Area) : Prop :=
  ∀ v, d v ↔ (∃ s, s ≠ [] ∧ accepts (k v) s = true)
def regular (axes : Sheet) (b : Boundary) : Area := fun v =>
  grid axes v = true ∧ b v = none

theorem existing (k : Guard) (v : Facts) :
    admissible (k v) = true ↔ ∃ s, s ≠ [] ∧ accepts (k v) s = true := by
  rw [(document k v).1]
  constructor
  · rintro ⟨s,h⟩
    refine ⟨s,?_,h⟩
    intro eq
    rw [eq,no_empty] at h
    contradiction
  · rintro ⟨s,_,h⟩
    exact ⟨s,h⟩

theorem in_frame {k : Guard} {a : Sheet} {b : Boundary} {w : Nat}
    {cols : Row} (cert : Certified k a b w cols) (v : Facts)
    (h : grid a v = true) : admissible (k v) = true ↔ b v = none :=
  (document k v).1.trans ((cert.2.2 v h).2.1).symm

theorem beyond (a : Sheet) (j : Time → Row → Gate) (v : Facts)
    (h : grid a v ≠ true) : admissible (profile a j v) = false := by
  unfold profile signature
  by_cases z : (a.length != v.length || v.head? != some 1) = true
  · rw [if_pos z]
    rfl
  · rw [if_neg z,if_pos (show (!grid a v) = true by simp [h])]
    rfl

theorem exact_frame {k : Guard} {a : Sheet} {b : Boundary} {w : Nat}
    {cols : Row} (cert : Certified k a b w cols) (j : Time → Row → Gate)
    (v : Facts) (atEntry : k v = profile a j v) :
    admissible (k v) = true ↔ regular a b v := by
  by_cases h : grid a v = true
  · simpa only [regular,h,true_and] using in_frame cert v h
  · simp only [regular,h,false_and,atEntry,beyond a j v h,Bool.false_eq_true]

theorem exact_area {k : Guard} {a : Sheet} {b : Boundary} {w : Nat}
    {cols : Row} (cert : Certified k a b w cols) (j : Time → Row → Gate)
    (atEntry : k = profile a j) : LivesOn k (regular a b) := by
  intro v
  rw [← existing]
  exact (exact_frame cert j v (congrFun atEntry v)).symm

theorem range_length (ok : Nat → Bool) (i : Nat) (a : Sheet) (v : Facts)
    (h : withRange ok i a v = true) : v.length = a.length := by
  have len (axes : Sheet) (fs : Facts) (hg : grid axes fs = true) : fs.length = axes.length := by
    induction axes generalizing fs with
    | nil => cases fs <;> simp_all [grid]
    | cons x xs ih =>
      cases fs with
      | nil => contradiction
      | cons f fs =>
        simp only [grid,Bool.and_eq_true] at hg
        simp [ih _ hg.2]
  induction i generalizing a v with
  | zero =>
    cases a <;> cases v <;> simp only [withRange,Bool.and_eq_true] at h <;> try contradiction
    simp [len _ _ h.2]
  | succ i ih =>
    cases a <;> cases v <;> simp only [withRange,Bool.and_eq_true] at h <;> try contradiction
    simp [ih _ _ h.2]

def stretching (a : Sheet) (i : Nat) (ok : Nat → Bool) : Area
  | v@(1 :: _ :: _ :: _ :: _ :: _ :: _) => withRange ok i a v = true
  | _ => False
def broad (a : Sheet) (i : Nat) (ok : Nat → Bool) (b : Boundary) : Area :=
  fun v => (grid a v = true ∨ stretching a i ok v) ∧ b v = none

def ExtensionLaw (a : Sheet) (i : Nat) (ok : Nat → Bool) (b : Boundary)
    (judge : Time → Row → Gate) :=
  ∀ c t k l m xs, withRange ok i a (1::c::t::k::l::m::xs) = true →
    (admissible (judge ⟨c,t,k,l,m⟩ xs) = true ↔ b (1::c::t::k::l::m::xs) = none)

theorem interval_frame {k : Guard} {a : Sheet} {b : Boundary} {w : Nat}
    {cols : Row} (cert : Certified k a b w cols)
    (i : Nat) (ok : Nat → Bool) (j : Time → Row → Gate)
    (law : ExtensionLaw a i ok b j) (v : Facts) (atEntry : k v = wider a i ok j v) :
    admissible (k v) = true ↔ broad a i ok b v := by
  by_cases h : grid a v = true
  · simpa only [broad,h,true_or,true_and] using in_frame cert v h
  simp only [broad,h,false_or,atEntry,wider]
  split
  · rename_i c t s l m xs
    simp only [stretching]
    split
    · rename_i permitted
      rw [law _ _ _ _ _ _ permitted]
      simp only [permitted,true_and]
    · rename_i absent
      simp [absent,beyond _ _ _ h]
  · rename_i alt
    simp only [halt,admissible,Bool.false_eq_true]
    unfold stretching
    split
    · exfalso
      exact alt _ _ _ _ _ _ rfl
    · simp

theorem interval_area {k : Guard} {a : Sheet} {b : Boundary} {w : Nat}
    {cols : Row} (cert : Certified k a b w cols)
    (i : Nat) (ok : Nat → Bool) (j : Time → Row → Gate)
    (atEntry : k = wider a i ok j) (law : ExtensionLaw a i ok b j) :
    LivesOn k (broad a i ok b) := by
  intro v
  rw [← existing]
  exact (interval_frame cert i ok j law v (congrFun atEntry v)).symm

end Ledger.Audit
