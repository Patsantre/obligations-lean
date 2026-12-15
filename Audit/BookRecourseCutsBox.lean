import Audit.BookRecourseCutsLedger
namespace Obligations.Audit.BookRecourseCuts
open PluralObligation Recourse BookSolidaryCuts BookDemand BookLossShare
open PluralObligation.Account (ExternalEvent)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n g k face : Nat}
open BookMatrix (Vector drop erase plus minus single point fill fill_spec le_total)

variable (lo hi : Vector n) (t : Nat)
def room := fun i => hi i - lo i
def box (b : Vector n) := (∀ i, lo i ≤ b i ∧ b i ≤ hi i) ∧ sumMembers n b = t

def build := fun i => lo i + fill n (room lo hi) (t - sumMembers n lo) i

theorem built (ok : ∀ i, lo i ≤ hi i) (l : sumMembers n lo ≤ t) (h : t ≤ sumMembers n hi) :
    box lo hi t (build lo hi t) := by
  have amt : sumMembers n (room lo hi) + sumMembers n lo = sumMembers n hi := minus hi lo ok
  obtain ⟨bounds,x⟩ := fill_spec (room lo hi) (t-sumMembers n lo)
  rw [Nat.min_eq_left (by omega)] at x
  constructor
  · intro i
    have e : fill n (room lo hi) (t-sumMembers n lo) i ≤ hi i - lo i := bounds i
    have z := ok i
    unfold build
    omega
  unfold build
  rw [plus,x]
  exact Nat.add_sub_of_le l

theorem boxExact :
    (∃ b, box lo hi t b) ↔ (∀ i, lo i ≤ hi i) ∧ sumMembers n lo ≤ t ∧ t ≤ sumMembers n hi := by
  constructor
  · rintro ⟨b,h,rfl⟩
    exact ⟨fun i => Nat.le_trans (h i).1 (h i).2,
      RecourseAllocation.sum_le _ _ (fun i => (h i).1),RecourseAllocation.sum_le _ _ (fun i => (h i).2)⟩
  rintro ⟨ok,l,h⟩
  exact ⟨_,built lo hi t ok l h⟩

def put (v : Vector n) (j : Fin n) (x : Nat) : Vector n := fun i => if i = j then x else v i

theorem sumPut (v : Vector n) (j : Fin n) (x : Nat) :
    sumMembers n (put v j x) = sumMembers n (drop v j) + x := by
  have eq : put v j x = fun i => drop v j i + single j x i := by
    funext i
    by_cases h : i = j <;> simp [put,drop,single,h]
  rw [eq,plus,point]

theorem atCell (ok : ∀ i, lo i ≤ hi i) (j : Fin n) (x : Nat) :
    (∃ b, box lo hi t b ∧ b j = x) ↔
    lo j ≤ x ∧ x ≤ hi j ∧ sumMembers n (drop lo j) + x ≤ t ∧
      t ≤ sumMembers n (drop hi j) + x := by
  have le : ∀ i, put lo j x i ≤ put hi j x i := by
    intro i
    by_cases u : i = j <;> simp [put,u,ok]
  have ex := boxExact (put lo j x) (put hi j x) t
  rw [sumPut,sumPut,and_iff_right le] at ex
  constructor
  · rintro ⟨b,⟨w,e⟩,rfl⟩
    refine ⟨(w j).1,(w j).2,ex.mp ⟨b,?_,e⟩⟩
    intro i
    by_cases u : i = j <;> simp [put,u,w]
  rintro ⟨a,b,bounds⟩
  obtain ⟨z,w,e⟩ := ex.mpr bounds
  have q := w j
  simp [put] at q
  have eq : z j = x := by omega
  refine ⟨z,⟨?_,e⟩,eq⟩
  intro i
  by_cases u : i = j
  · subst i;rw [eq];exact ⟨a,b⟩
  simpa [put,u] using w i

end Obligations.Audit.BookRecourseCuts
