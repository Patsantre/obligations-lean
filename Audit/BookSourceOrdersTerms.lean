import Audit.BookSourceOrdersSearch
import Audit.BookRanksSources
namespace Obligations.Audit.BookSourceOrders
open BookPriority
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open BookRanks ProperPerformanceConsistency Consistency Composition

structure Question where
  origin : Origin
  data : Facts
  contract : Option Nat
  byLaw : Level → Nat
  otherAct : Option Nat
  custom : Option Nat
  usual : Option Nat

variable (q : Question) (z : Result)

def standards : Sources (fun _ : Unit => Nat)
  | _, .terms => q.contract
  | _, .statute => match z with | .chosen i => some (q.byLaw i) | _ => none
  | _, .otherAct => q.otherAct
  | _, .custom => q.custom
  | _, .usual => q.usual

def allSources : List Source := [.terms,.statute,.otherAct,.custom,.usual]
theorem exhaustive (i : Source) : i ∈ allSources := by cases i <;> decide

def voidPrimary :=
  allSources.all fun i => !primarySource i || (standards q z () i).isNone

theorem voidExact : voidPrimary q z = true ↔
    ∀ i, primarySource i = true → standards q z () i = none := by
  have emp (x : Option Nat) : x.isNone = true ↔ x = none := by cases x <;> simp
  simp only [voidPrimary,List.all_eq_true,exhaustive,forall_const,Bool.or_eq_true,
    Bool.not_eq_true,emp]
  exact forall_congr' fun i => by cases primarySource i <;> simp

theorem filterMem {A B : Type} (f : A → Option B) (xs : List A) (n : B) :
    n ∈ xs.filterMap f ↔ ∃ i ∈ xs, f i = some n := by
  induction xs with
  | nil => simp [List.filterMap]
  | cons i xs ih =>
    cases e : f i <;> simp [List.filterMap,e,ih,or_and_right,exists_or,eq_comm]

theorem appendMem {A : Type} (x : A) (a b : List A) :
    x ∈ a ++ b ↔ x ∈ a ∨ x ∈ b := by
  induction a <;> simp_all [or_assoc]

theorem bindMem {A B : Type} (f : A → List B) (xs : List A) (n : B) :
    n ∈ xs.bind f ↔ ∃ i ∈ xs, n ∈ f i := by
  induction xs with
  | nil => simp [List.bind]
  | cons i xs ih =>
    change n ∈ f i ++ xs.bind f ↔ _
    simp [appendMem,ih,or_and_right,exists_or]

def values := allSources.filterMap fun i =>
  if primarySource i || voidPrimary q z then standards q z () i else none

theorem chosen (n : Nat) :
    n ∈ values q z ↔ ∃ i, BookRanks.selected (standards q z) () i n := by
  simp only [values,filterMem,exhaustive,true_and]
  apply exists_congr
  intro i
  simp only [BookRanks.selected,← voidExact,Bool.or_eq_true]
  split <;> simp_all

def hearing (n : Nat) : Assessment (History Unit (Sigma (fun _ : Unit => Nat)) (Unit → Nat)) Unit :=
  ⟨⟨rules (standards q z),fun _ => n⟩,⟨0,0⟩,⟨0,0⟩,()⟩

theorem covered :
    Covered (rules (standards q z)) ↔ values q z ≠ [] := by
  rw [covered_exact]
  constructor
  · intro g no
    have bad (i : Source) (n : Nat) (a : BookRanks.selected (standards q z) () i n) : False := by
      have m := (chosen q z n).mpr ⟨i,a⟩
      rw [no] at m
      cases m
    obtain ⟨i,n,h⟩ := g ()
    refine bad i n ⟨h,.inr ?_⟩
    intro j p
    cases e : standards q z () j with
    | none => rfl
    | some v => exact (bad j v ⟨e,.inl p⟩).elim
  intro h i
  cases i
  cases e : values q z with
  | nil => contradiction
  | cons n ns =>
    obtain ⟨j,a⟩ := (chosen q z n).mp (by simp [e])
    exact ⟨j,n,a.1⟩

theorem meets (n : Nat) : MeetsSources (hearing q z n).history ↔
    ∀ v ∈ values q z, n = v := by
  rw [meetsSources_iff]
  change (rules (standards q z)).Proper (fun _ => n) ↔ _
  rw [proper_exact]
  constructor
  · intro h v m
    obtain ⟨i,g⟩ := (chosen q z v).mp m
    exact h () i v g
  rintro h ⟨⟩ i v g
  exact h _ ((chosen q z v).mpr ⟨i,g⟩)

theorem proper (n : Nat) : Witness performance (hearing q z n) .proper ↔
    values q z ≠ [] ∧ ∀ v ∈ values q z, n = v := by
  constructor
  · intro w
    exact ⟨(covered q z).mp w.1.1,(meets q z n).mp w.1.2⟩
  rintro ⟨g,h⟩
  obtain ⟨x,w⟩ := performance_realizable (hearing q z n) rfl
  cases x with
  | proper => exact w
  | improper => exact (w.1 ((meets q z n).mpr h)).elim
  | undetermined => exact (w.1.1 ((covered q z).mpr g)).elim

theorem blank (n : Nat) : Witness performance (hearing q z n) .undetermined ↔
    values q z = [] := by
  constructor
  · intro w
    exact Classical.byContradiction fun g => w.1.1 ((covered q z).mpr g)
  intro h
  obtain ⟨x,w⟩ := performance_realizable (hearing q z n) rfl
  cases x with
  | undetermined => exact w
  | improper => exact (w.1 ((meets q z n).mpr (by simp [h]))).elim
  | proper => exact ((covered q z).mp w.1.1 h).elim

end Obligations.Audit.BookSourceOrders
