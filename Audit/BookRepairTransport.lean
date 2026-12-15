import Audit.BookRepairDefault
namespace Obligations.Audit.BookRepairDefault
open BookFill BookFill.ChargeTests BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable (t : BookReadings.Terms) (p : Profile)
variable {K J : Type} (b : Block K) (u v : b.Source) (diff : K → Prop)

def forward :=
  ∀ x, b.solved t p u x → ∃ y, b.solved t p v y ∧ ∀ i, x i ≠ y i ↔ diff i

def transfer := forward t p b u v diff ∧ forward t p b v u diff

def outside (diff : K → Prop) (query : b.values → Prop) :=
  ∀ x y, (∀ i, ¬ diff i → x i = y i) → query x → query y

theorem preserve (f : forward t p b u v diff) (query : b.values → Prop)
    (insensitive : outside b diff query) :
    (∃ x, b.solved t p u x ∧ query x) → ∃ y, b.solved t p v y ∧ query y := by
  rintro ⟨x,hx,q⟩
  obtain ⟨y,hy,e⟩ := f x hx
  exact ⟨y,hy,insensitive x y (fun i h => Classical.byContradiction fun ne => h ((e i).mp ne)) q⟩

theorem equivalent (f : transfer t p b u v diff) (query : b.values → Prop)
    (insensitive : outside b diff query) :
    (∃ x, b.solved t p u x ∧ query x) ↔ ∃ y, b.solved t p v y ∧ query y :=
  ⟨preserve t p b u v diff f.1 query insensitive,preserve t p b v u diff f.2 query insensitive⟩

def changed (i : WorkKey) := i = .court ∨ i = .retained

theorem repairTransfer : transfer t p (workBlock String) (workSource repair)
    (workSource hypotheticalRepair) changed := by
  obtain ⟨a,h,ha,hh,_⟩ := simultaneous t p
  constructor
  · exact fun x hx => ⟨h,hh,exactChange t p x h hx hh⟩
  · intro x hx
    refine ⟨a,ha,fun i => ?_⟩
    rw [ne_comm]
    exact exactChange t p a x ha hx i

variable (c : Block J) (s : c.Source)
def onLeft : K ⊕ J → Prop
  | .inl i => diff i
  | .inr _ => False

def onRight : J ⊕ K → Prop
  | .inl _ => False
  | .inr i => diff i

theorem left (sep : Split b c) (f : forward t p b u v diff) :
    forward t p (combine b c sep) (combineSource b c sep u s)
      (combineSource b c sep v s) (onLeft diff) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := f (fun i => x (.inl i)) (fun i => hx (.inl i))
  refine ⟨combineValues b c sep y (fun i => x (.inr i)),?_,?_⟩
  · rintro (i|i)
    · exact hy i
    exact hx (.inr i)
  rintro (i|i)
  · exact e i
  exact iff_of_false (fun bad => bad rfl) id

theorem right (sep : Split c b) (f : forward t p b u v diff) :
    forward t p (combine c b sep) (combineSource c b sep s u)
      (combineSource c b sep s v) (onRight diff) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := f (fun i => x (.inr i)) (fun i => hx (.inr i))
  refine ⟨combineValues c b sep (fun i => x (.inl i)) y,?_,?_⟩
  · rintro (i|i)
    · exact hx (.inl i)
    exact hy i
  rintro (i|i)
  · exact iff_of_false (fun bad => bad rfl) id
  exact e i

theorem extendLeft (sep : Split b c) (f : transfer t p b u v diff) :
    transfer t p (combine b c sep) (combineSource b c sep u s)
      (combineSource b c sep v s) (onLeft diff) :=
  ⟨left t p b u v diff c s sep f.1,left t p b v u diff c s sep f.2⟩

theorem extendRight (sep : Split c b) (f : transfer t p b u v diff) :
    transfer t p (combine c b sep) (combineSource c b sep s u)
      (combineSource c b sep s v) (onRight diff) :=
  ⟨right t p b u v diff c s sep f.1,right t p b v u diff c s sep f.2⟩
end Obligations.Audit.BookRepairDefault
