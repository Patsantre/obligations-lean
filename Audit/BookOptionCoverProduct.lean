import Audit.BookLocalGlobalDecision
namespace Obligations.Audit.BookOptionCover
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {J : Type} {U : J → Type} [DecidableEq J]
variable (menu : ∀ j, List (U j)) (base : ∀ j, U j)

def setAt (w : ∀ j, U j) (j : J) (x : U j) : ∀ k, U k :=
  fun k => if e : j = k then e ▸ x else w k

def expand : List J → List (∀ j, U j)
  | [] => [base]
  | j::js => (menu j).bind fun x => (expand js).map fun w => setAt w j x

def size : List J → Nat
  | [] => 1
  | j::js => (menu j).length * size js

theorem count (js : List J) : (expand menu base js).length = size menu js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [expand,size]
    generalize menu j = xs
    induction xs with
    | nil => simp [List.bind]
    | cons x xs h =>
      simp only [List.bind,List.map_cons,List.join,List.length_append,List.length_map,List.length_cons,ih] at *
      rw [h,Nat.succ_mul,Nat.add_comm]

theorem covers (js : List J) (w : ∀ j, U j) (h : ∀ j ∈ js, w j ∈ menu j) :
    ∃ u ∈ expand menu base js, ∀ j ∈ js, u j = w j := by
  induction js with
  | nil => exact ⟨base,.head _,by simp⟩
  | cons j js ih =>
    obtain ⟨u,m,e⟩ := ih fun k b => h k (.tail _ b)
    refine ⟨setAt u j (w j), BookJointChoice.bind_mem.mpr
      ⟨w j,h j (.head _),List.mem_map.mpr ⟨u,m,rfl⟩⟩,?_⟩
    intro k b
    by_cases eq : j = k
    · subst k; simp [setAt]
    exact (dif_neg eq).trans (e k ((List.mem_cons.mp b).resolve_left (Ne.symm eq)))

theorem partial_cover (js : List J) (w : ∀ j, U j)
    (ok : ∀ j ∈ js, ∃ x, x ∈ menu j) :
    ∃ u ∈ expand menu base js, ∀ j ∈ js, w j ∈ menu j → u j = w j := by
  induction js with
  | nil => exact ⟨base,.head _,by simp⟩
  | cons j js ih =>
    obtain ⟨u,m,e⟩ := ih fun k b => ok k (.tail _ b)
    have pick : ∃ x ∈ menu j, w j ∈ menu j → x = w j := by
      by_cases h : w j ∈ menu j
      · exact ⟨w j,h,fun _ => rfl⟩
      obtain ⟨x,b⟩ := ok j (.head _)
      exact ⟨x,b,fun v => False.elim (h v)⟩
    obtain ⟨x,b,h⟩ := pick
    refine ⟨setAt u j x, BookJointChoice.bind_mem.mpr
      ⟨x,b,List.mem_map.mpr ⟨u,m,rfl⟩⟩,?_⟩
    intro k v good
    by_cases eq : j = k
    · subst k; simp [setAt,h good]
    exact (dif_neg eq).trans (e k ((List.mem_cons.mp v).resolve_left (Ne.symm eq)) good)

end Obligations.Audit.BookOptionCover
