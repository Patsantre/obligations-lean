import Audit.BookSharedSourcesModes
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open SuretyConsistency (FilingBounds)
variable {Y K : Type} (rs : List (Row Y K)) (m : Mode)
  (sig : Y → FilingBounds) (f : Assignment K)

def request (y : Y) (n : Nat) :=
  ∃ r z, questionAt rs m f r z ∧ r.journal = y ∧ n ∈ values r.question z

def informed := ∀ r z, questionAt rs m f r z → values r.question z ≠ []

theorem amountsExact (read : Y → Option Nat) :
    answers rs m read f ↔ informed rs m f ∧ ∀ y n, request rs m f y n → read y = some n := by
  constructor
  · intro h
    refine ⟨fun r z g => ((proper ..).mp (h r z g).choose_spec.2).1,?_⟩
    rintro y n ⟨r,z,g,rfl,a⟩
    obtain ⟨v,e,w⟩ := h r z g
    exact e.trans (congrArg some (((proper ..).mp w).2 n a))
  rintro ⟨cov,all⟩ r z g
  have p := cov r z g
  have found : ∃ v, v ∈ values r.question z := by
    cases eq : values r.question z with
    | nil => contradiction
    | cons v _ => exact ⟨v,by simp⟩
  obtain ⟨n,h⟩ := found
  have e (t) (b : t ∈ values r.question z) := all _ t ⟨r,z,g,rfl,b⟩
  exact ⟨n,e n h,(proper ..).mpr ⟨p,fun v a => Option.some.inj ((e n h).symm.trans (e v a))⟩⟩

def conditions := informed rs m f ∧
  (∀ y n, request rs m f y n → BookEffective.legal (sig y) n) ∧
  ∀ y n z v, request rs m f y n → request rs m f z v → sig y = sig z → n = v

def amountsOf (a : Branch Y K) := values a.row.question a.outcome

def compare (a b : Branch Y K) :=
  !(amountsOf a).isEmpty &&
    (amountsOf a).all fun n => decide (BookEffective.legal (sig a.row.journal) n) &&
      (amountsOf b).all fun v => !sameKey (sig a.row.journal) (sig b.row.journal) || n == v

theorem compareExact (a b : Branch Y K) : compare sig a b = true ↔
    amountsOf a ≠ [] ∧ ∀ n ∈ amountsOf a, BookEffective.legal (sig a.row.journal) n ∧
      ∀ v ∈ amountsOf b, sig a.row.journal = sig b.row.journal → n = v := by
  have emp (xs : List Nat) : (!xs.isEmpty) = true ↔ xs ≠ [] := by cases xs <;> simp [List.isEmpty]
  simp only [compare,Bool.and_eq_true,emp,List.all_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,Bool.not_eq_true,beq_iff_eq]
  simp [Classical.or_iff_not_imp_left,keyEq]

theorem localExact : conditions rs m sig f ↔
    ∀ a ∈ paths rs, ∀ b ∈ paths rs, allowed rs m f a → allowed rs m f b →
      compare sig a b = true := by
  constructor
  · rintro ⟨cov,legal,same⟩ ⟨r,z,p⟩ i ⟨s,t,l⟩ j h k
    have x := (describes rs m f r z).mpr ⟨p,i,h⟩
    have y := (describes rs m f s t).mpr ⟨l,j,k⟩
    exact (compareExact ..).mpr ⟨cov r z x,fun n a =>
      ⟨legal _ n ⟨r,z,x,rfl,a⟩,fun v b => same _ n _ v ⟨r,z,x,rfl,a⟩ ⟨s,t,y,rfl,b⟩⟩⟩
  intro h
  refine ⟨?_,?_,?_⟩
  · intro r z x
    obtain ⟨p,i,g⟩ := (describes ..).mp x
    exact ((compareExact ..).mp (h _ i _ i g g)).1
  · rintro y n ⟨r,z,x,rfl,a⟩
    obtain ⟨p,i,g⟩ := (describes ..).mp x
    exact (((compareExact ..).mp (h _ i _ i g g)).2 n a).1
  rintro y n u v ⟨r,z,x,rfl,a⟩ ⟨s,t,w,rfl,b⟩
  obtain ⟨p,i,g⟩ := (describes ..).mp x
  obtain ⟨l,j,k⟩ := (describes ..).mp w
  exact (((compareExact ..).mp (h _ i _ j g k)).2 n a).2 v b

variable [DecidableEq K]

def pairs := (paths rs).all fun a => (paths rs).all fun b =>
  !jointCheck rs m a b || compare sig a b

theorem pairsExact : pairs rs m sig = true ↔ ∀ g, valid rs g → conditions rs m sig g := by
  simp only [pairs,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,localExact]
  constructor
  · intro h g v a i b j x y
    have e := (jointExact ..).mpr ⟨g,v,x,y⟩
    exact (h a i b j).resolve_left (by simp [e])
  intro h a i b j
  cases e : jointCheck rs m a b with
  | false => exact .inl rfl
  | true =>
    obtain ⟨g,v,x,y⟩ := (jointExact ..).mp e
    exact .inr (h g v a i b j x y)

end Obligations.Audit.BookSharedSources
