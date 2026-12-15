import Audit.BookJointAmountsPlan
namespace Obligations.Audit.BookJointAmounts
open BookJointChoice
variable {E J V : Type} [DecidableEq E]
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open ParagraphFields
variable {X : Type}
open BookFill.Identity BookReadings BookChronology SuretyConsistency
variable {Id P : Type} [DecidableEq Id] [DecidableEq P] {profile : Profile}
  (d : Case Id P profile)
local notation "History" => Lawsuits Id P

instance : DecidableEq FilingBounds := fun a b => by
  cases a
  cases b
  simp only [FilingBounds.mk.injEq]
  infer_instance

def tables : List FilingBounds → List (FilingBounds → Nat)
  | [] => [fun _ => 0]
  | x :: xs =>
    (values x).bind fun v => (tables xs).map fun t y => if y = x then v else t y

theorem enumerate (xs : List FilingBounds) (n : FilingBounds → Nat)
    (allowed : ∀ x ∈ xs, n x ∈ values x) :
    ∃ t ∈ tables xs, ∀ x ∈ xs, t x = n x := by
  induction xs with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons x xs ih =>
    obtain ⟨t,m,h⟩ := ih (fun y b => allowed y (.tail _ b))
    refine ⟨_,bind_mem.mpr ⟨_,allowed x (.head _),List.mem_map.mpr ⟨t,m,rfl⟩⟩,?_⟩
    intro y b
    split
    · subst y
      rfl
    · rcases List.mem_cons.mp b with rfl|b
      · contradiction
      exact h y b

theorem admissible (xs : List FilingBounds) (t : FilingBounds → Nat) (m : t ∈ tables xs) :
    ∀ x ∈ xs, t x ∈ values x := by
  induction xs generalizing t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,a,b⟩ := bind_mem.mp m
    obtain ⟨k,g,rfl⟩ := List.mem_map.mp b
    intro y e
    by_cases id : y = x
    · subst y
      simpa using a
    simp [id] at e ⊢
    exact ih k g y e

variable (hist : J → Lawsuits Id P) (r : J → Nat → List (Content E))

def distinct : List FilingBounds → List FilingBounds
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem kept (x : FilingBounds) (xs : List FilingBounds) :
    x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [distinct]
    split
    · rw [ih,List.mem_cons]
      constructor
      · exact Or.inr
      rintro (rfl|m) <;> assumption
    simp [ih]

def compute (key : J → FilingBounds) (js : List J) :=
  check (fun t j => r j (t (key j))) (tables (distinct (js.map key))) js

def search (js : List J) := compute r (fun j => bounds d (hist j)) js

theorem found (js : List J) :
    search d hist r js = true ↔
      ∃ m, BookGround.printed d (byDocket d) m ∧
        solve (js.map (fun j => r j (m (hist j)))) ≠ [] := by
  rw [search,compute,check_exact]
  constructor
  · rintro ⟨t,mem,z,h⟩
    refine ⟨_,complete d t,(successful _).mpr ⟨z,?_⟩⟩
    intro row u
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp u
    have ok := admissible _ _ mem _ ((kept ..).mpr (List.mem_map.mpr ⟨j,m,rfl⟩))
    simpa only [fill,if_pos ok] using h j m
  rintro ⟨m,ok,yes⟩
  have good (x) (u : x ∈ js.map (fun j => bounds d (hist j))) :
      factor d m x ∈ values x := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp u
    rw [recover d m ok]
    exact ((printed d m).mp ok).1 _
  obtain ⟨t,mem,hit⟩ := enumerate (distinct (js.map (fun j => bounds d (hist j)))) _
    (fun x u => good x ((kept ..).mp u))
  obtain ⟨z,h⟩ := (successful _).mp yes
  refine ⟨t,mem,z,fun j g => ?_⟩
  change covers z (r j (t (bounds d (hist j))))
  rw [hit _ ((kept ..).mpr (List.mem_map.mpr ⟨j,g,rfl⟩)),recover d m ok]
  exact h _ (List.mem_map.mpr ⟨j,g,rfl⟩)

theorem decide105 :
    joint d hist r ↔ ∀ js : List J, search d hist r js = true := by
  simp only [found,finite105]

end Obligations.Audit.BookJointAmounts
