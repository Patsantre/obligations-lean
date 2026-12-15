import Audit.BookExchangeCutsComplete
import Audit.BookAccessoryTests
namespace Obligations.Audit.BookAccessoryCuts
open Security BookAccessory PluralObligation
open BookMatrix (fill fill_spec plus minus)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {K P : Type} [DecidableEq K] {m n : Nat}

structure Sources (K : Type) (m n : Nat) where
  assets : Fin m → Nat
  terms : Fin m → Fin n → Instrument K

abbrev Payments (m n : Nat) := Fin m → Fin n → Nat

def total (x : Payments m n) := sumMembers m (fun i => sumMembers n (x i))

def add (x y : Payments m n) : Payments m n := fun i j => x i j + y i j

theorem totalAdd (x y : Payments m n) : total (add x y) = total x + total y := by
  unfold total add
  simp only [plus]

variable (p : Position K P) (s : Sources K m n) (allowed : Nat) (x : Payments m n)

def budget (i : Fin m) := min (s.assets i) (ceiling p (s.terms i))

def limit := min (min allowed p.due) (sumMembers m (budget p s))

def safe :=
  (∀ i, fits p (s.terms i) (x i) ∧ sumMembers n (x i) ≤ s.assets i) ∧
  total x ≤ min allowed p.due

theorem rowBound (h : safe p s allowed x) (i : Fin m) :
    sumMembers n (x i) ≤ budget p s i :=
  Nat.le_min.mpr ⟨(h.1 i).2,(achievable ..).mp ⟨x i,(h.1 i).1,rfl⟩⟩

theorem bound (h : safe p s allowed x) : total x ≤ limit p s allowed :=
  Nat.le_min.mpr ⟨h.2,RecourseAllocation.sum_le _ _ (rowBound p s allowed x h)⟩

theorem next (h : safe p s allowed x) (q : Nat) :
    (∃ y, safe p s allowed (add x y) ∧ total y = q) ↔ total x + q ≤ limit p s allowed := by
  constructor
  · rintro ⟨y,v,rfl⟩
    rw [← totalAdd]
    exact bound _ _ _ _ v
  intro le
  let left := fun i => budget p s i - sumMembers n (x i)
  have eq : sumMembers m left + total x = sumMembers m (budget p s) :=
    minus _ _ (rowBound p s allowed x h)
  unfold limit at le
  obtain ⟨caps,amt⟩ := fill_spec left q
  rw [Nat.min_eq_left (by omega)] at amt
  have each (i : Fin m) : ∃ y, fits p (s.terms i) (fun j => x i j + y j) ∧
      sumMembers n y = fill m left q i := by
    apply (extend _ _ _ (h.1 i).1 _).mpr
    have u : fill m left q i ≤ budget p s i - sumMembers n (x i) := caps i
    have v := rowBound p s allowed x h i
    have t : sumMembers n (x i) + fill m left q i ≤ budget p s i := by omega
    unfold budget at t
    omega
  let y := fun i => Classical.choose (each i)
  have ok (i) := Classical.choose_spec (each i)
  have ty : total y = q := (congrArg (sumMembers m)
    (show (fun i => sumMembers n (y i)) = fill m left q from funext (fun i => (ok i).2))).trans amt
  refine ⟨y,⟨fun i => ⟨(ok i).1,?_⟩,?_⟩,ty⟩
  · unfold add
    rw [plus,show sumMembers n (y i) = _ from (ok i).2]
    have u : fill m left q i ≤ budget p s i - sumMembers n (x i) := caps i
    have v := rowBound p s allowed x h i
    have t : sumMembers n (x i) + fill m left q i ≤ budget p s i := by omega
    exact Nat.le_trans t (Nat.min_le_left ..)
  rw [totalAdd,ty]
  omega

end Obligations.Audit.BookAccessoryCuts
