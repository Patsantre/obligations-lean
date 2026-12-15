import Audit.BookSourceOrdersTerms
namespace Obligations.Audit.BookSourceOrders
open BookPriority
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
open BookRanks ProperPerformanceConsistency Consistency Composition

variable (q : Question)

def justified (f : Facts) (z : Result) :=
  completes q.data f ∧ match z with
    | .chosen i => authority f q.origin i
    | _ => search f (route q.origin) = z

def casesOf := outcomes q.data (route q.origin)

theorem options (z : Result) :
    z ∈ casesOf q ↔ ∃ f, justified q f z := by
  cases z with
  | chosen i => exact authorityExact q.data q.origin i
  | _ => exact exactList _ _ (routes q.origin) _

theorem applies (f : Facts) (z : Result) :
    justified q f z ↔ completes q.data f ∧ search f (route q.origin) = z := by
  cases z <;> simp [justified,chosen_exact,authority]

def coveredAll := (casesOf q).all (fun z => !(values q z).isEmpty)
def demands := (casesOf q).bind (values q)

theorem allCovered : coveredAll q = true ↔ ∀ z ∈ casesOf q, values q z ≠ [] := by
  simp only [coveredAll,List.all_eq_true,Bool.not_eq_true]
  exact forall_congr' fun z => forall_congr' fun _ => by cases values q z <;> simp [List.isEmpty]

theorem gapExact : coveredAll q = false ↔
    ∃ f z, justified q f z ∧ ∀ n, Witness performance (hearing q z n) .undetermined := by
  rw [← Bool.not_eq_true,allCovered]
  constructor
  · intro no
    apply Classical.byContradiction
    intro h
    apply no
    intro z m e
    obtain ⟨f,g⟩ := (options q z).mp m
    exact h ⟨f,z,g,fun n => (blank q z n).mpr e⟩
  rintro ⟨f,z,g,h⟩ ok
  exact ok z ((options q z).mpr ⟨f,g⟩) ((blank q z 0).mp (h 0))

def confirms (result : Option Nat) :=
  ∀ f z, justified q f z → ∃ n, result = some n ∧ Witness performance (hearing q z n) .proper

theorem confirmation (result : Option Nat) :
    confirms q result ↔ coveredAll q = true ∧ ∀ n ∈ demands q, result = some n := by
  rw [allCovered]
  constructor
  · intro a
    have each (z : Result) (g : z ∈ casesOf q) :
        ∃ n, result = some n ∧ values q z ≠ [] ∧ ∀ v ∈ values q z, n = v := by
      obtain ⟨f,b⟩ := (options q z).mp g
      obtain ⟨n,e,h⟩ := a f z b
      exact ⟨n,e,(proper q z n).mp h⟩
    refine ⟨fun z g => (each z g).choose_spec.2.1,?_⟩
    intro n m
    obtain ⟨z,g,h⟩ := (bindMem ..).mp m
    obtain ⟨v,e,_,same⟩ := each z g
    exact e.trans (congrArg some (same n h))
  rintro ⟨cov,all⟩ f z g
  have hit := (options q z).mpr ⟨f,g⟩
  have e := cov z hit
  have found : ∃ n, n ∈ values q z := by
    cases eq : values q z with
    | nil => contradiction
    | cons n _ => exact ⟨n,by simp⟩
  obtain ⟨n,m⟩ := found
  have eq (v) (h : v ∈ values q z) := all v ((bindMem ..).mpr ⟨z,hit,h⟩)
  exact ⟨n,eq n m,(proper q z n).mpr ⟨e,fun v h => Option.some.inj ((eq n m).symm.trans (eq v h))⟩⟩

theorem determination (result : Option Nat) :
    confirms q result ↔ ∀ f, completes q.data f →
      ∃ n, result = some n ∧ Witness performance (hearing q (search f (route q.origin)) n) .proper := by
  constructor
  · exact fun h f a => h f _ ((applies ..).mpr ⟨a,rfl⟩)
  intro h f z g
  obtain ⟨a,rfl⟩ := (applies ..).mp g
  exact h f a

end Obligations.Audit.BookSourceOrders
