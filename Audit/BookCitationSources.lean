import Audit.BookCitationVerdict
import Audit.BookCoreReduce
namespace Obligations.Audit.BookCitation
open EvidenceCopies
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookIndemnity BookApportion BookCell

def select (ds : List Direction) (names : List String) :=
  ds.filter fun d => decide (d.source ∈ names)

def sources : List Direction → List String
  | [] => []
  | d::ds => if d.source ∈ sources ds then sources ds else d.source :: sources ds

theorem occurs (ds : List Direction) (s : String) :
    s ∈ sources ds ↔ ∃ d ∈ ds, d.source = s := by
  induction ds with
  | nil => simp [sources]
  | cons d ds ih =>
    rw [sources]
    have e : (∃ x ∈ d::ds, x.source = s) ↔ s = d.source ∨ ∃ x ∈ ds, x.source = s := by
      constructor
      · rintro ⟨x,m,rfl⟩
        cases m with
        | head => exact Or.inl rfl
        | tail _ h => exact Or.inr ⟨x,h,rfl⟩
      rintro (rfl|⟨x,h,t⟩)
      · exact ⟨d,.head _,rfl⟩
      exact ⟨x,.tail _ h,t⟩
    rw [e,← ih]
    split
    · rename_i m
      exact ⟨Or.inr,fun h => h.elim (fun eq => eq.symm ▸ m) id⟩
    exact List.mem_cons

theorem unique (ds : List Direction) : distinct (sources ds) := by
  induction ds with
  | nil => trivial
  | cons d ds ih =>
    rw [sources]
    split
    · exact ih
    next h => exact ⟨h,ih⟩

theorem in_select (ds : List Direction) (ss : List String) (x : Direction) :
    x ∈ select ds ss ↔ x ∈ ds ∧ x.source ∈ ss := by
  simp only [select,List.mem_filter,decide_eq_true_eq]

theorem retained (ds : List Direction) (ss : List String) (all : ∀ d ∈ ds, d.source ∈ ss) :
    select ds ss = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h := ih (fun x m => all x (.tail _ m))
    simp [select] at h
    simp [select,all d (.head _),h]

theorem appended (d : Direction) (xs ys : List Direction) : d ∈ xs ++ ys ↔ d ∈ xs ∨ d ∈ ys := by
  induction xs <;> simp_all [or_assoc]

theorem both (ps ns : List Direction) :
    select ps (sources (ps ++ ns)) = ps ∧ select ns (sources (ps ++ ns)) = ns := by
  exact ⟨retained _ _ (fun d m => (occurs ..).mpr ⟨d,(appended ..).mpr (.inl m),rfl⟩),
    retained _ _ (fun d m => (occurs ..).mpr ⟨d,(appended ..).mpr (.inr m),rfl⟩)⟩

theorem fewer (ls : Schedule) (xs : Book) (ds : List Direction) (v : Tables)
    (s t : List String) (incl : ∀ i ∈ s, i ∈ t)
    (h : evidence ls xs (select ds t) v) : evidence ls xs (select ds s) v := by
  intro d m
  obtain ⟨orig,e⟩ := (in_select ..).mp m
  exact h d ((in_select ..).mpr ⟨orig,incl _ e⟩)

end Obligations.Audit.BookCitation
