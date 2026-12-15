import Audit.BookPriorityRegistry
namespace Obligations.Audit.BookPriority

def completes (data full : Level → Status) :=
  ∀ i, full i ≠ .unknown ∧ (data i ≠ .unknown → full i = data i)

def fill (data : Level → Status) (alt : Status) (i : Level) :=
  if data i = .unknown then alt else data i

theorem completed (data : Level → Status) (alt : Status) (h : alt ≠ .unknown) :
    completes data (fill data alt) := by
  intro i
  by_cases e : data i = .unknown <;> simp [fill,e,h]

theorem stable (data full : Level → Status) (ok : completes data full)
    (xs : List Level) (known : ∀ i, search data xs ≠ .unknown i) :
    search full xs = search data xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases h : data i with
    | unknown => exact False.elim (known i (by simp [search,h]))
    | absent =>
      have e := (ok i).2 (by simp [h])
      simp only [search,e,h] at known ⊢
      exact ih known
    | applicable | excluded =>
      have e := (ok i).2 (by simp [h])
      simp [search,e,h]

theorem alternatives (data : Level → Status) (xs : List Level) (i : Level)
    (stop : search data xs = .unknown i) :
    search (fill data .applicable) xs = .chosen i ∧
    search (fill data .excluded) xs = .excluded i := by
  induction xs with
  | nil => cases stop
  | cons j xs ih =>
    cases h : data j <;> simp [search,h] at stop
    · simpa only [search,show fill data .applicable j = .absent by simp [fill,h],
        show fill data .excluded j = .absent by simp [fill,h]] using ih stop
    · subst j
      simp [search,fill,h]

theorem ambiguity (data : Level → Status) (xs : List Level) :
    (∃ i, search data xs = .unknown i) ↔
      ∃ a b, completes data a ∧ completes data b ∧ search a xs ≠ search b xs := by
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨x,y⟩ := alternatives data xs i h
    exact ⟨_,_,completed data .applicable (by decide),completed data .excluded (by decide),
      by rw [x,y]; simp⟩
  rintro ⟨a,b,ha,hb,ne⟩
  apply Classical.byContradiction
  intro no
  have known : ∀ i, search data xs ≠ .unknown i := fun i h => no ⟨i,h⟩
  exact ne ((stable data a ha xs known).trans (stable data b hb xs known).symm)

end Obligations.Audit.BookPriority
