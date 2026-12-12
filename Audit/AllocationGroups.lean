import Audit.AllocationSplit

/- Реконструкция. Один вариант локального исхода действует на всю ведомость.
Каждая группа имеет собственный итог. -/
namespace Obligations.Audit.AllocationGroups
open Consistency Composition AllocationUses AllocationSearch
open ReturnCapacity (sum distinct sum_eq)
variable {I J H R : Type}

abbrev Group (I : Type) := List I × Nat

def fields : List (Group I) → List I
  | [] => []
  | g :: gs => g.1 ++ fields gs

def amount : List (Group I) → Nat
  | [] => 0
  | g :: gs => g.2 + amount gs

def Balanced (gs : List (Group I)) (x : I → Nat) :=
  ∀ g ∈ gs, sum x g.1 = g.2

theorem append_sum (x : I → Nat) (is js : List I) :
    sum x (is ++ js) = sum x is + sum x js := by
  induction is with
  | nil => simp [sum]
  | cons i is ih => simp [sum,ih,Nat.add_assoc]

theorem total (gs : List (Group I)) (x : I → Nat) (h : Balanced gs x) :
    sum x (fields gs) = amount gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [fields,amount,append_sum,h g (.head _),ih (fun u m => h u (.tail _ m))]

theorem member_append {i : I} {is js : List I} : i ∈ is ++ js ↔ i ∈ is ∨ i ∈ js := by
  induction is with
  | nil => simp
  | cons k ks ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem subset (gs : List (Group I)) (g : Group I) (m : g ∈ gs) :
    ∀ i ∈ g.1, i ∈ fields gs := by
  induction gs with
  | nil => contradiction
  | cons u us ih =>
    intro i hi
    rw [fields,member_append]
    rcases List.mem_cons.mp m with rfl | t
    · exact .inl hi
    · exact .inr (ih t i hi)

variable [DecidableEq I]
theorem separate (is js : List I) (d : distinct (is ++ js)) :
    distinct is ∧ distinct js ∧ ∀ i ∈ js, i ∉ is := by
  induction is with
  | nil => exact ⟨trivial,d,by simp⟩
  | cons i is ih =>
    change (i ∉ is ++ js ∧ distinct (is ++ js)) at d
    rw [member_append,not_or] at d
    obtain ⟨l,r,s⟩ := ih d.2
    exact ⟨⟨d.1.1,l⟩,r,fun j m => by
      simp only [List.mem_cons,not_or]
      exact ⟨fun e => d.1.2 (e ▸ m),s j m⟩⟩

def ready (gs : List (Group I)) (b : Bounds I) :=
  gs.all fun g => room g.1 g.2 b

def assemble (b : Bounds I) : List (Group I) → I → Nat
  | [],_ => 0
  | g :: gs,i => if i ∈ g.1 then choose g.1 g.2 b i else assemble b gs i

theorem available (gs : List (Group I)) (b : Bounds I) (x : I → Nat)
    (fit : Fits (fields gs) b x) (bal : Balanced gs x) : ready gs b = true :=
  List.all_eq_true.mpr fun g m =>
    necessary _ _ _ x (fun i h => fit i (subset gs g m i h)) (bal g m)

theorem construct (gs : List (Group I)) (b : Bounds I) (d : distinct (fields gs))
    (ok : ready gs b = true) :
    Fits (fields gs) b (assemble b gs) ∧ Balanced gs (assemble b gs) := by
  induction gs with
  | nil => simp [fields,Fits,Balanced]
  | cons g gs ih =>
    obtain ⟨l,r,dis⟩ := separate g.1 (fields gs) d
    have checks := List.all_eq_true.mp ok
    obtain ⟨left,eq⟩ := sufficient _ _ l b (checks g (.head _))
    obtain ⟨right,bal⟩ := ih r (List.all_eq_true.mpr fun u m => checks u (.tail _ m))
    have first (i) (m : i ∈ g.1) : assemble b (g::gs) i = choose g.1 g.2 b i := by
      rw [assemble,if_pos m]
    have rest (i) (m : i ∈ fields gs) : assemble b (g::gs) i = assemble b gs i := by
      rw [assemble,if_neg (dis i m)]
    constructor
    · intro i m
      rw [fields,member_append] at m
      rcases m with h | h
      · rw [first i h]; exact left i h
      · rw [rest i h]; exact right i h
    · intro u m
      rcases List.mem_cons.mp m with rfl | h
      · exact (sum_eq _ _ _ first).trans eq
      · exact (sum_eq _ _ _ (fun i mi => rest i (subset gs u h i mi))).trans (bal u h)

variable (gs : List (Group I)) (rows : J → List (Bounds I))

def search : List J → Bounds I → List (I → Nat)
  | [],b => if ready gs b then [assemble b gs] else []
  | j :: js,b => (rows j).bind fun r =>
      if ready gs (meet b r) then search js (meet b r) else []

theorem sound (d : distinct (fields gs)) (js : List J) (b : Bounds I) (x : I → Nat)
    (m : x ∈ search gs rows js b) :
    Fits (fields gs) b x ∧ Balanced gs x ∧ Admits (fields gs) rows js x := by
  induction js generalizing b with
  | nil =>
    rw [search] at m
    split at m
    · rename_i h
      simp at m
      subst x
      obtain ⟨l,r⟩ := construct gs b d h
      exact ⟨l,r,by simp [Admits]⟩
    · contradiction
  | cons j js ih =>
    rw [search] at m
    obtain ⟨r,mem,m⟩ := (Composition.member_bind ..).mp m
    split at m
    · obtain ⟨fit,eq,rest⟩ := ih _ m
      obtain ⟨base,one⟩ := (meet_iff ..).mp fit
      refine ⟨base,eq,?_⟩
      intro k mk
      rcases List.mem_cons.mp mk with rfl | tail
      · exact ⟨r,mem,one⟩
      · exact rest k tail
    · contradiction

theorem complete (js : List J) (b : Bounds I) (x : I → Nat)
    (fit : Fits (fields gs) b x) (eq : Balanced gs x) (ok : Admits (fields gs) rows js x) :
    ∃ y, y ∈ search gs rows js b := by
  induction js generalizing b with
  | nil =>
    rw [search,if_pos (available gs b x fit eq)]
    exact ⟨_,.head _⟩
  | cons j js ih =>
    obtain ⟨r,mem,one⟩ := ok j (.head _)
    have next := (meet_iff _ b r x).mpr ⟨fit,one⟩
    obtain ⟨y,m⟩ := ih _ next (fun k mk => ok k (.tail _ mk))
    rw [search]
    refine ⟨y,(Composition.member_bind ..).mpr ⟨r,mem,?_⟩⟩
    rwa [if_pos (available gs _ _ next eq)]

variable (base : Bounds I) (a : Assessment H R) (uses : J → Use I H R)

def Describes (u : Use I H R) (rs : List (Bounds I)) :=
  ∀ x, Fits (fields gs) base x → Balanced gs x →
    (Allows (fields gs) u a x ↔ ∃ r ∈ rs, Fits (fields gs) r x)

theorem ordinary (u : Use I H R) (rs : List (Bounds I))
    (ok : Represents (fields gs) (amount gs) base u a rs) :
    Describes gs base a u rs := fun x fit bal => ok x fit (total gs x bal)

def Full (x : I → Nat) :=
  Balanced gs x ∧ ∃ o : Outcome a uses, o.1 = x ∧
    Witness (AllocationUses.model (fields gs) (amount gs) base a uses) a o

theorem exact_search (d : distinct (fields gs)) (js : List J)
    (all : ∀ j, (uses j).active a → j ∈ js)
    (ok : ∀ j ∈ js, Describes gs base a (uses j) (rows j)) :
    (∀ x ∈ search gs rows js base, Full gs base a uses x) ∧
    ((∃ x, x ∈ search gs rows js base) ↔ ∃ x, Full gs base a uses x) := by
  have good (x) (m : x ∈ search gs rows js base) : Full gs base a uses x := by
    obtain ⟨fit,bal,each⟩ := sound gs rows d js base x m
    refine ⟨bal,(AllocationUses.lift ..).mp ⟨fit,total gs x bal,?_⟩⟩
    intro j h
    exact (ok j (all j h) x fit bal).mpr (each j (all j h)) h
  refine ⟨good,⟨fun ⟨x,m⟩ => ⟨x,good x m⟩,?_⟩⟩
  rintro ⟨x,bal,w⟩
  obtain ⟨fit,_,each⟩ := (AllocationUses.lift ..).mpr w
  exact complete gs rows js base x fit bal (fun j m => (ok j m x fit bal).mp (each j))

end Obligations.Audit.AllocationGroups
