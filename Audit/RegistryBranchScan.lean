import Audit.RegistryBranches

namespace Obligations.Audit.RegistryBranches
open Consistency Composition LocalVariants ParagraphFields RegistrySearch RegistryPaths
open RegistryExtension VariantEnumeration
variable {H R K I J : Type} {V : K → Type}

variable {X Y : Type} [DecidableEq I] (menu : I → List X) (test : (I → X) → Option Y)

/-- Поиск прерывается при первом свидетельстве. Повтор одного индекса
не создаёт двух разных ответов на одно применение. -/
def scan : List I → (I → X) → Option Y
  | [],f => test f
  | i::ids,f => PathWitness.first
      (fun x => scan ids (fun j => if j = i then x else f j)) (menu i)

theorem scan_iff (ids : List I) (f : I → X) :
    (scan menu test ids f).isSome = true ↔
      ∃ choice : I → X, (∀ i ∈ ids, choice i ∈ menu i) ∧
        (∀ i, i ∉ ids → choice i = f i) ∧ (test choice).isSome = true := by
  induction ids generalizing f with
  | nil =>
    rw [scan]
    constructor
    · exact fun hit => ⟨f,by simp,fun _ _ => rfl,hit⟩
    rintro ⟨choice,_,same,h⟩
    rwa [show f = choice from funext fun i => (same i (by simp)).symm]
  | cons i ids ih =>
    rw [scan,PathWitness.first_some,List.any_eq_true]
    constructor
    · rintro ⟨x,m,h⟩
      obtain ⟨choice,mem,same,last⟩ := (ih _).mp h
      refine ⟨choice,List.forall_mem_cons.mpr ⟨?_,mem⟩,?_,last⟩
      · by_cases inside : i ∈ ids
        · exact mem _ inside
        simpa [same i inside] using m
      intro j missing
      simp only [List.mem_cons,not_or] at missing
      simpa [missing.1] using same j missing.2
    rintro ⟨choice,mem,same,last⟩
    refine ⟨choice i,mem _ (.head _),(ih _).mpr ⟨choice,fun j m => mem j (.tail _ m),?_,last⟩⟩
    intro j missing
    by_cases eq : j = i
    · simp [eq]
    simpa [eq] using same j (by simp [eq,missing])

theorem scan_ok (ids : List I) (f : I → X) (y : Y) (ok : scan menu test ids f = some y) :
    ∃ choice : I → X, (∀ i ∈ ids, choice i ∈ menu i) ∧
      (∀ i, i ∉ ids → choice i = f i) ∧ test choice = some y := by
  induction ids generalizing f with
  | nil => exact ⟨f,by simp,fun _ _ => rfl,ok⟩
  | cons i ids ih =>
    rw [scan] at ok
    obtain ⟨x,m,h⟩ := PathWitness.first_ok _ _ _ ok
    obtain ⟨choice,mem,same,last⟩ := ih _ h
    refine ⟨choice,List.forall_mem_cons.mpr ⟨?_,mem⟩,?_,last⟩
    · by_cases inside : i ∈ ids
      · exact mem _ inside
      simpa [same i inside] using m
    intro j missing
    simp only [List.mem_cons,not_or] at missing
    simpa [missing.1] using same j missing.2

end Obligations.Audit.RegistryBranches
