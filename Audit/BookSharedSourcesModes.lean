import Audit.BookSharedSourcesPaths
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

inductive Mode where
  | after | before
  deriving DecidableEq

variable {Y K : Type} (rs : List (Row Y K)) (m : Mode)

def admits (f g : Assignment K) := valid rs g ∧ (m = .after → f = g)

def questionAt (f : Assignment K) (r : Row Y K) (z : Result) :=
  ∃ g, admits rs m f g ∧ occurs rs g r z

def allowed (f : Assignment K) (a : Branch Y K) :=
  ∃ g, admits rs m f g ∧ fits g a.requires

theorem describes (f : Assignment K) (r : Row Y K) (z : Result) :
    questionAt rs m f r z ↔ ∃ ps, ⟨r,z,ps⟩ ∈ paths rs ∧ allowed rs m f ⟨r,z,ps⟩ := by
  constructor
  · rintro ⟨g,h,o⟩
    obtain ⟨ps,i,t⟩ := (explains rs g h.1 r z).mp o
    exact ⟨ps,i,g,h,t⟩
  rintro ⟨ps,i,g,h,t⟩
  exact ⟨g,h,(explains rs g h.1 r z).mpr ⟨ps,i,t⟩⟩

theorem afterAt (f : Assignment K) (v : valid rs f) (r : Row Y K) (z : Result) :
    questionAt rs .after f r z ↔
      r ∈ rs ∧ search (f ∘ r.key) (route r.question.origin) = z := by
  constructor
  · rintro ⟨g,⟨_,eq⟩,a,b⟩
    cases eq rfl
    exact ⟨a,((BookSourceOrders.applies ..).mp b).2⟩
  rintro ⟨a,b⟩
  exact ⟨f,⟨v,fun _ => rfl⟩,a,(BookSourceOrders.applies ..).mpr ⟨v.2 _ a,b⟩⟩

def stable (read : Y → Option Nat) (f : Assignment K) :=
  ∀ r ∈ rs, ∃ n, read r.journal = some n ∧
    Consistency.Composition.Witness ProperPerformanceConsistency.performance
      (hearing r.question (search (f ∘ r.key) (route r.question.origin)) n) .proper

def answers (read : Y → Option Nat) (f : Assignment K) :=
  ∀ r z, questionAt rs m f r z → ∃ n, read r.journal = some n ∧
    Consistency.Composition.Witness ProperPerformanceConsistency.performance (hearing r.question z n) .proper

theorem answerAfter (read : Y → Option Nat) (f : Assignment K) (v : valid rs f) :
    answers rs .after read f ↔ stable rs read f := by
  constructor
  · exact fun h r g => h r _ ((afterAt rs f v r _).mpr ⟨g,rfl⟩)
  intro h r z a
  obtain ⟨g,rfl⟩ := (afterAt rs f v r z).mp a
  exact h r g

theorem answerBefore (read : Y → Option Nat) (f : Assignment K) :
    answers rs .before read f ↔ ∀ g, valid rs g → stable rs read g := by
  constructor
  · intro h g v r a
    exact h r _ ⟨g,⟨v,by simp⟩,a,(BookSourceOrders.applies ..).mpr ⟨v.2 _ a,rfl⟩⟩
  rintro h r z ⟨g,⟨v,_⟩,a,b⟩
  rw [← ((BookSourceOrders.applies ..).mp b).2]
  exact h g v r a

variable [DecidableEq K]

def jointCheck (a b : Branch Y K) :=
  match m with
  | .after => together rs a b
  | .before => together rs a a && together rs b b

theorem jointExact (a b : Branch Y K) : jointCheck rs m a b = true ↔
    ∃ f, valid rs f ∧ allowed rs m f a ∧ allowed rs m f b := by
  cases m with
  | after =>
    rw [jointCheck,joint]
    constructor
    · rintro ⟨f,v,x,y⟩
      exact ⟨f,v,⟨f,⟨v,fun _ => rfl⟩,x⟩,f,⟨v,fun _ => rfl⟩,y⟩
    rintro ⟨f,v,⟨g,⟨_,e⟩,x⟩,h,⟨_,d⟩,y⟩
    cases e rfl; cases d rfl
    exact ⟨f,v,x,y⟩
  | before =>
    rw [jointCheck,Bool.and_eq_true,joint,joint]
    constructor
    · rintro ⟨⟨g,v,x,_⟩,h,u,y,_⟩
      exact ⟨g,v,⟨g,⟨v,by simp⟩,x⟩,h,⟨u,by simp⟩,y⟩
    rintro ⟨_,_,⟨g,⟨v,_⟩,x⟩,h,⟨u,_⟩,y⟩
    exact ⟨⟨g,v,x,x⟩,h,u,y,y⟩

end Obligations.Audit.BookSharedSources
