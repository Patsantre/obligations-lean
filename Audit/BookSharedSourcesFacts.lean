import Audit.BookSourceOrdersComplete
namespace Obligations.Audit.BookSharedSources
open BookPriority BookSourceOrders
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Pins (K : Type) := List (K × Status)
abbrev Assignment (K : Type) := K → Status
variable {K Y : Type}

structure Row (Y K : Type) where
  journal : Y
  question : Question
  key : Level → K

def full (f : Assignment K) := ∀ k, f k ≠ .unknown
def fits (f : Assignment K) (l : Pins K) := ∀ a ∈ l, f a.1 = a.2

theorem append (f : Assignment K) (x y : Pins K) :
    fits f (x ++ y) ↔ fits f x ∧ fits f y := by
  simp only [fits,appendMem]
  exact ⟨fun h => ⟨fun i g => h i (.inl g),fun i g => h i (.inr g)⟩,
    fun ⟨a,b⟩ i g => g.elim (a i) (b i)⟩

theorem headPin (f : Assignment K) (k : K) (v : Status) (xs : Pins K) :
    fits f ((k,v)::xs) ↔ f k = v ∧ fits f xs := by
  simp [fits]

def levels : List Level :=
  [.supply,.sale,.named,.contract,.obligations,.transactions,.similar,.principles,
   .tort,.enrichment,.corporate,.restitution]

theorem allLevels (i : Level) : i ∈ levels := by cases i <;> decide

def pins (r : Row Y K) : Pins K :=
  levels.filterMap fun i => if r.question.data i = .unknown then none else some (r.key i,r.question.data i)

def background (rs : List (Row Y K)) := rs.bind pins

def valid (rs : List (Row Y K)) (f : Assignment K) :=
  full f ∧ ∀ r ∈ rs, completes r.question.data (f ∘ r.key)

theorem recorded (r : Row Y K) (f : Assignment K) (ok : full f) :
    fits f (pins r) ↔ completes r.question.data (f ∘ r.key) := by
  constructor
  · intro h i
    refine ⟨ok _,fun e => h (r.key i,r.question.data i) ?_⟩
    exact (filterMem ..).mpr ⟨i,allLevels i,if_neg e⟩
  intro h a m
  obtain ⟨i,_,e⟩ := (filterMem ..).mp m
  split at e
  · cases e
  rename_i ne
  cases e
  exact (h i).2 ne

theorem dataExact (rs : List (Row Y K)) (f : Assignment K) :
    valid rs f ↔ full f ∧ fits f (background rs) := by
  apply and_congr_right
  intro h
  constructor
  · intro v a m
    obtain ⟨r,g,e⟩ := (bindMem ..).mp m
    exact (recorded r f h).mpr (v r g) _ e
  intro v r g
  exact (recorded r f h).mp (fun a m => v a ((bindMem ..).mpr ⟨r,g,m⟩))

def agrees [DecidableEq K] (xs : Pins K) :=
  xs.all fun a => decide (a.2 ≠ .unknown) &&
    xs.all fun b => decide (a.1 = b.1 → a.2 = b.2)

theorem consistent [DecidableEq K] (xs : Pins K) :
    agrees xs = true ↔ ∃ f, full f ∧ fits f xs := by
  simp only [agrees,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    have pick (k : K) : ∃ v : Status, v ≠ .unknown ∧ ∀ a ∈ xs, a.1 = k → v = a.2 := by
      by_cases m : ∃ a ∈ xs, a.1 = k
      · obtain ⟨a,g,rfl⟩ := m
        exact ⟨_,(h a g).1,fun b e eq => (h a g).2 b e eq.symm⟩
      exact ⟨.absent,by decide,fun b e eq => (m ⟨b,e,eq⟩).elim⟩
    exact ⟨fun k => (pick k).choose,fun k => (pick k).choose_spec.1,
      fun a g => (pick a.1).choose_spec.2 a g rfl⟩
  rintro ⟨f,h,v⟩ a g
  exact ⟨(v a g) ▸ h a.1,fun b e eq => (v a g).symm.trans ((congrArg f eq).trans (v b e))⟩

theorem backgroundExact [DecidableEq K] (rs : List (Row Y K)) :
    agrees (background rs) = true ↔ ∃ f, valid rs f := by
  simp only [consistent,dataExact]

end Obligations.Audit.BookSharedSources
