import Audit.BookDeriveTests
namespace Obligations.Audit.BookCore
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

variable {A : Type} [DecidableEq A]
def dropOne (x : A) (xs : List A) := xs.filter fun y => decide (y ≠ x)

theorem kept (x y : A) (xs : List A) : y ∈ dropOne x xs ↔ y ∈ xs ∧ y ≠ x := by
  simp only [dropOne,List.mem_filter,decide_eq_true_eq]

def reduce (test : List A → Bool) : List A → List A → List A
  | [],xs => xs
  | q::qs,xs =>
    let ys := dropOne q xs
    reduce test qs (if test ys then xs else ys)

def irreducible (ok : List A → Prop) (xs : List A) :=
  ¬ ok xs ∧ ∀ x ∈ xs, ok (dropOne x xs)

variable (test : List A → Bool) (ok : List A → Prop)

theorem small (qs xs : List A) : ∀ x ∈ reduce test qs xs, x ∈ xs := by
  induction qs generalizing xs with
  | nil => exact fun _ h => h
  | cons q qs ih =>
    intro x h
    have e := ih _ x (show x ∈ reduce test qs (if test (dropOne q xs) then xs else dropOne q xs) from h)
    split at e
    · exact e
    · exact ((kept _ _ _).mp e).1

theorem minimize (correct : ∀ xs, test xs = true ↔ ok xs)
    (weaken : ∀ xs ys, (∀ x ∈ xs, x ∈ ys) → ok ys → ok xs)
    (qs xs : List A) (bad : ¬ok xs) :
    ¬ok (reduce test qs xs) ∧
    ∀ x ∈ qs, x ∈ reduce test qs xs → ok (dropOne x (reduce test qs xs)) := by
  induction qs generalizing xs with
  | nil => exact ⟨bad,by simp⟩
  | cons q qs ih =>
    simp only [reduce]
    split
    · rename_i e
      obtain ⟨n,h⟩ := ih xs bad
      refine ⟨n,?_⟩
      intro x m t
      rcases List.mem_cons.mp m with rfl|b
      · apply weaken _ _ _ ((correct _).mp e)
        intro y g
        obtain ⟨w,d⟩ := (kept _ _ _).mp g
        exact (kept _ _ _).mpr ⟨small test qs xs y w,d⟩
      · exact h x b t
    · rename_i e
      obtain ⟨n,h⟩ := ih (dropOne q xs) (fun g => e ((correct _).mpr g))
      refine ⟨n,?_⟩
      intro x m t
      rcases List.mem_cons.mp m with rfl|b
      · exact (((kept _ _ _).mp (small test _ _ _ t)).2 rfl).elim
      · exact h x b t

def diagnose (xs : List A) := if test xs then none else some (reduce test xs xs)

theorem diagnosis (correct : ∀ xs, test xs = true ↔ ok xs)
    (weaken : ∀ xs ys, (∀ x ∈ xs, x ∈ ys) → ok ys → ok xs)
    (xs : List A) :
    (diagnose test xs = none ↔ ok xs) ∧
    ∀ ys, diagnose test xs = some ys → irreducible ok ys := by
  unfold diagnose
  split
  · rename_i e
    simp [(correct _).mp e]
  · rename_i e
    have bad := mt (correct xs).mpr e
    refine ⟨by simp [bad],?_⟩
    rintro ys h
    cases h
    have g := minimize test ok correct weaken xs xs bad
    exact ⟨g.1,fun x m => g.2 x (small test xs xs x m) m⟩

end Obligations.Audit.BookCore
