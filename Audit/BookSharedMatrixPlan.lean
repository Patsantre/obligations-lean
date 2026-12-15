import Audit.BookElectionCourseComplete
import Audit.BookJointBasisTests
namespace Obligations.Audit.BookSharedMatrix
open BookMatrix PluralObligation Consistency Composition
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n m : Nat}

def dominates (x p : Matrix n m) := ∀ i j, p i j ≤ x i j
def diff (x p : Matrix n m) : Matrix n m := fun i j => x i j - p i j
def add (p l : Matrix n m) : Matrix n m := fun i j => p i j + l i j

variable (r : Vector n) (c : Vector m)
def review (p : Matrix n m) : Assessment (Data n m) Unit :=
  ⟨⟨r,c,p⟩,⟨0,0⟩,⟨0,0⟩,()⟩

def extendsPaid (p x : Matrix n m) :=
  ∃ left, Witness model (review r c p) left ∧ x = add p left

theorem singleExact (p x : Matrix n m) :
    extendsPaid r c p x ↔ realizes r c x ∧ dominates x p := by
  constructor
  · rintro ⟨l,h,rfl⟩
    exact ⟨h.1,fun i j => Nat.le_add_right _ _⟩
  rintro ⟨v,le⟩
  have eq : x = add p (diff x p) :=
    funext fun i => funext fun j => (Nat.add_sub_of_le (le i j)).symm
  have fit : fits r c p (diff x p) := by
    change realizes r c (add p (diff x p))
    rw [← eq]
    exact v
  have valid : model.admissible (review r c p) := (posting_iff ..).mp ⟨_,fit⟩
  exact ⟨_,(witness_iff _ valid _).mpr fit,eq⟩

def peak (ps : List (Matrix n m)) : Matrix n m :=
  fun i j => ps.foldr (fun p z => max (p i j) z) 0

theorem peakExact (ps : List (Matrix n m)) (x : Matrix n m) :
    dominates x (peak ps) ↔ ∀ p ∈ ps, dominates x p := by
  induction ps with
  | nil => simp [peak,dominates]
  | cons p ps ih =>
    rw [List.forall_mem_cons,← ih]
    have mx (a b d : Nat) : max a b ≤ d ↔ a ≤ d ∧ b ≤ d := by omega
    exact ⟨fun h => ⟨fun i j => ((mx (p i j) (peak ps i j) (x i j)).mp (h i j)).1,fun i j => ((mx (p i j) (peak ps i j) (x i j)).mp (h i j)).2⟩,
      fun h i j => (mx (p i j) (peak ps i j) (x i j)).mpr ⟨h.1 i j,h.2 i j⟩⟩

def common (ps : List (Matrix n m)) (x : Matrix n m) :=
  realizes r c x ∧ ∀ p ∈ ps, extendsPaid r c p x

theorem commonExact (ps : List (Matrix n m)) (x : Matrix n m) :
    common r c ps x ↔ extendsPaid r c (peak ps) x := by
  simp only [common,singleExact,peakExact]
  exact ⟨fun h => ⟨h.1,fun p u => (h.2 p u).2⟩,
    fun h => ⟨h.1,fun p u => ⟨h.1,h.2 p u⟩⟩⟩

def valid (ps : List (Matrix n m)) :=
  sumMembers n r = sumMembers m c ∧ within r c (peak ps)

theorem existsExact (ps : List (Matrix n m)) :
    (∃ x, common r c ps x) ↔ valid r c ps := by
  simp only [commonExact,extendsPaid]
  constructor
  · rintro ⟨_,l,h,_⟩
    exact (posting_iff ..).mp ⟨l,h.1⟩
  intro h
  obtain ⟨l,w⟩ := joint (review r c (peak ps)) h
  exact ⟨_,l,w,rfl⟩

end Obligations.Audit.BookSharedMatrix
