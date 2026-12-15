import Audit.BookPriorityUnknown
namespace Obligations.Audit.BookSourceOrders
open BookPriority
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

abbrev Facts := Level → Status

def outcomes (d : Facts) : List Level → List Result
  | [] => [.exhausted]
  | i::xs => match d i with
    | .applicable => [.chosen i]
    | .excluded => [.excluded i]
    | .absent => outcomes d xs
    | .unknown => .chosen i :: .excluded i :: outcomes d xs

def distinct : List Level → Bool
  | [] => true
  | i::xs => decide (i ∉ xs) && distinct xs

theorem routes (o : Origin) : distinct (route o) = true := by cases o <;> decide

variable (d f : Facts) (xs : List Level)

theorem covers (h : completes d f) : search f xs ∈ outcomes d xs := by
  induction xs with
  | nil => simp [outcomes,search]
  | cons i xs ih =>
    cases a : d i with
    | unknown =>
      have ne := (h i).1
      cases b : f i <;> simp [outcomes,search,a,b,ih] at *
    | absent | applicable | excluded =>
      have b := (h i).2 (by simp [a])
      simp [outcomes,search,a,b,ih]

def setAt (i : Level) (v : Status) (j : Level) := if j = i then v else f j

theorem setOk (h : completes d f) (i : Level) (a : d i = .unknown)
    (v : Status) (ok : v ≠ .unknown) : completes d (setAt f i v) := by
  intro j
  by_cases eq : j = i
  · subst j; simp [setAt,a,ok]
  simpa [setAt,eq] using h j

theorem unchanged (i : Level) (v : Status) (a : i ∉ xs) :
    search (setAt f i v) xs = search f xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have ne : j ≠ i := fun g => a (List.mem_cons.mpr (.inl g.symm))
    have rest : i ∉ xs := fun m => a (.tail _ m)
    rw [search,search,show setAt f i v j = f j by simp [setAt,ne],ih rest]

theorem exactList (ok : distinct xs = true) (z : Result) :
    z ∈ outcomes d xs ↔ ∃ f, completes d f ∧ search f xs = z := by
  refine ⟨?_,fun ⟨f,h,e⟩ => e ▸ covers d f xs h⟩
  induction xs with
  | nil =>
    intro h
    simp [outcomes] at h
    exact ⟨_,completed d .absent (by decide),h.symm⟩
  | cons i xs ih =>
    simp only [distinct,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases a : d i with
    | absent =>
      intro h
      obtain ⟨f,g,r⟩ := ih ok.2 (by simpa [outcomes,a] using h)
      exact ⟨f,g,by simp [search,(g i).2 (by simp [a]),a,r]⟩
    | applicable | excluded =>
      intro h
      simp [outcomes,a] at h
      exact ⟨_,completed d .absent (by decide),by simp [search,fill,a,h]⟩
    | unknown =>
      intro h
      simp only [outcomes,a,List.mem_cons] at h
      rcases h with rfl|rfl|m
      · exact ⟨_,completed d .applicable (by decide),by simp [search,fill,a]⟩
      · exact ⟨_,completed d .excluded (by decide),by simp [search,fill,a]⟩
      obtain ⟨f,g,r⟩ := ih ok.2 m
      refine ⟨_,setOk d f g i a .absent (by decide),?_⟩
      rw [search,show setAt f i .absent i = .absent by simp [setAt],unchanged f xs i _ ok.1,r]

def authority (o : Origin) (i : Level) :=
  f i = .applicable ∧ ∃ before after, route o = before ++ i :: after ∧
    ∀ j ∈ before, f j = .absent

theorem authorityExact (o : Origin) (i : Level) :
    .chosen i ∈ outcomes d (route o) ↔ ∃ f, completes d f ∧ authority f o i := by
  simp only [exactList d _ (routes o),authority,chosen_exact]

end Obligations.Audit.BookSourceOrders
