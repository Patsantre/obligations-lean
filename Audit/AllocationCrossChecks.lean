import Audit.AllocationOverlap

namespace Obligations.Audit.AllocationCrossChecks
open Consistency Composition AllocationUses AllocationSearch AllocationGroups AllocationOverlap
open ReturnCapacity (distinct)
variable {I J R H α β : Type} [DecidableEq I]

def pick (f : α → Option β) : List α → Option β
  | [] => none
  | a :: as => first (f a) (fun _ => pick f as)

theorem pick_ok (f : α → Option β) (p : α → β → Prop) (h : ∀ a, Correct (p a) (f a))
    (as : List α) : Correct (fun x => ∃ a ∈ as, p a x) (pick f as) := by
  induction as with
  | nil => simp [pick,Correct]
  | cons a as ih =>
    refine branch _ _ _ _ _ ?_ (h a) ih
    intro x
    simp only [List.mem_cons]
    constructor
    · rintro ⟨b,rfl|m,u⟩
      · exact .inl u
      · exact .inr ⟨b,m,u⟩
    · rintro (u|⟨b,m,u⟩)
      · exact ⟨a,.inl rfl,u⟩
      · exact ⟨b,.inr m,u⟩

theorem change_spec (p q : α → Prop) (o : Option α)
    (eq : ∀ x, p x ↔ q x) (ok : Correct p o) : Correct q o := by
  cases o with
  | none => exact fun x h => ok x ((eq x).mpr h)
  | some x => exact (eq x).mp ok

variable (gs checks : List (Group I)) (rows : J → List (Bounds I))

def search : List J → Bounds I → Option (I → Nat)
  | [],b => run gs checks b
  | j :: js,b => if ready gs b && ready checks b then
      pick (fun r => search js (meet b r)) (rows j)
    else none

theorem search_ok (d : distinct (fields gs)) (inc : Included gs checks)
    (js : List J) (b : Bounds I) :
    Correct (fun x => Target gs checks b x ∧ Admits (fields gs) rows js x)
      (search gs checks rows js b) := by
  induction js generalizing b with
  | nil =>
    exact change_spec _ _ _ (by simp [Admits]) (verified gs checks d inc _ b (Nat.lt_succ_self _))
  | cons j js ih =>
    rw [search]
    split
    · refine change_spec _ _ _ ?_ (pick_ok _ _ (fun r => ih (meet b r)) (rows j))
      intro x
      constructor
      · rintro ⟨r,m,⟨fit,bal,c⟩,rest⟩
        obtain ⟨l,u⟩ := (meet_iff ..).mp fit
        refine ⟨⟨l,bal,c⟩,?_⟩
        intro k t
        rcases List.mem_cons.mp t with rfl | h
        · exact ⟨r,m,u⟩
        · exact rest k h
      · rintro ⟨⟨fit,bal,c⟩,all⟩
        obtain ⟨r,m,u⟩ := all j (.head _)
        exact ⟨r,m,⟨(meet_iff ..).mpr ⟨fit,u⟩,bal,c⟩,fun k h => all k (.tail _ h)⟩
    · rename_i h
      rintro x ⟨⟨fit,bal,c⟩,_⟩
      apply h
      simp only [Bool.and_eq_true]
      exact ⟨available gs b x fit bal,available checks b x (fun i m => fit i (inc i m)) c⟩

variable (base : Bounds I) (a : Assessment H R) (uses : J → Use I H R)

def Realized (x : I → Nat) := Full gs base a uses x ∧ Balanced checks x

theorem exact_search (d : distinct (fields gs)) (inc : Included gs checks) (js : List J)
    (all : ∀ j, (uses j).active a → j ∈ js)
    (ok : ∀ j ∈ js, Describes gs base a (uses j) (rows j)) :
    Correct (Realized gs checks base a uses) (search gs checks rows js base) := by
  refine change_spec _ _ _ ?_ (search_ok gs checks rows d inc js base)
  intro x
  constructor
  · rintro ⟨⟨fit,bal,c⟩,each⟩
    refine ⟨⟨bal,(AllocationUses.lift ..).mp ⟨fit,total gs x bal,?_⟩⟩,c⟩
    intro j h
    exact (ok j (all j h) x fit bal).mpr (each j (all j h)) h
  · rintro ⟨⟨bal,w⟩,c⟩
    obtain ⟨fit,_,each⟩ := (AllocationUses.lift ..).mpr w
    exact ⟨⟨fit,bal,c⟩,fun j m => (ok j m x fit bal).mp (each j)⟩

theorem exists_iff (p : α → Prop) (o : Option α) (h : Correct p o) :
    (∃ x, p x) ↔ o.isSome = true := by
  cases o with
  | none => exact ⟨fun ⟨x,u⟩ => False.elim (h x u),by simp⟩
  | some x => exact ⟨fun _ => rfl,fun _ => ⟨x,h⟩⟩

end Obligations.Audit.AllocationCrossChecks
