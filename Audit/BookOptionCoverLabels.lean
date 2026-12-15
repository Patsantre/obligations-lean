import Audit.BookOptionCoverSample
namespace Obligations.Audit.BookOptionCover
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity LocalVariants BookReadings
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {J : Type} {U : J → Type} [DecidableEq J]
variable (menu : ∀ j, List (U j)) (base : ∀ j, U j)

theorem in_menu (js : List J) (w : ∀ j, U j)
    (m : w ∈ expand menu base js) (j : J) (b : j ∈ js) : w j ∈ menu j := by
  induction js generalizing w with
  | nil => cases b
  | cons k js ih =>
    obtain ⟨x,h,z,mem,rfl⟩ := (show ∃ x ∈ menu k, ∃ z ∈ expand menu base js, setAt z k x = w from by
      simpa only [expand,BookJointChoice.bind_mem,List.mem_map] using m)
    by_cases eq : k = j
    · subst k; simpa [setAt] using h
    simp only [setAt,dif_neg eq]
    exact ih _ mem ((List.mem_cons.mp b).resolve_left (Ne.symm eq))

def labels (js : List J) : List (Option (Sigma U)) :=
  none :: js.bind fun j => (menu j).map fun x => some ⟨j,x⟩

def total : List J → Nat
  | [] => 0
  | j::js => (menu j).length + total js

theorem length_labels (js : List J) : (labels menu js).length = total menu js + 1 := by
  unfold labels
  rw [List.length_cons]
  congr 1
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [total,List.bind,List.map_cons,List.join,List.length_append,List.length_map] at *
    rw [ih]

def square {X : Type} (xs : List X) := xs.bind fun x => xs.map (x,·)

theorem squares {X : Type} (xs : List X) : (square xs).length = xs.length * xs.length := by
  suffices h : ∀ ys : List X, (ys.bind fun y => xs.map (y,·)).length = ys.length * xs.length
    from h xs
  intro ys
  induction ys with
  | nil => simp [List.bind]
  | cons y ys ih =>
    simp only [List.bind,List.map_cons,List.join,List.length_append,List.length_map,List.length_cons] at *
    rw [ih,Nat.succ_mul,Nat.add_comm]

end Obligations.Audit.BookOptionCover
