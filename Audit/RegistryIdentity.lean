import Audit.RegistryViewRepair
import Audit.ParagraphSources

namespace Obligations.Audit.RegistryIdentity
open Consistency Composition Paragraphs ParagraphSources ParagraphFields LocalVariants RegistrySearch
open Surety (Moment)
variable {I C E H R K : Type} {V : K → Type}

structure Reference (C E : Type) where
  number : Paragraph
  claim : C
  event : E
  cut : Moment
  known : Moment

abbrev Key (C E : Type) := Root × C × E × Moment × Moment

def key (r : Reference C E) : Key C E :=
  (source r.number,r.claim,r.event,r.cut,r.known)

variable (refs : I → Reference C E)
abbrev Slot := {s : Key C E // ∃ i, key (refs i) = s}

def index (i : I) : Slot refs := ⟨key (refs i),i,rfl⟩

theorem same_iff (i j : I) :
    index refs i = index refs j ↔
      leader (refs i).number = leader (refs j).number ∧
      (refs i).claim = (refs j).claim ∧ (refs i).event = (refs j).event ∧
      (refs i).cut = (refs j).cut ∧ (refs i).known = (refs j).known := by
  simp [index,key,source,Subtype.mk.injEq]

local instance : DecidableEq Chapter := by
  intro a b; cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

local instance : DecidableEq Paragraph := by
  rintro ⟨c,i⟩ ⟨d,j⟩
  by_cases same : c = d
  · subst d
    by_cases num : i = j
    · subst j; exact isTrue rfl
    exact isFalse (by intro eq; cases eq; exact num rfl)
  exact isFalse (by intro eq; cases eq; exact same rfl)

instance slotEq [DecidableEq C] [DecidableEq E] : DecidableEq (Slot refs) := by
  unfold Slot Key Root
  infer_instance

def distinct [DecidableEq I] : List I → List I
  | [] => []
  | i :: xs => if i ∈ xs then distinct xs else i :: distinct xs

theorem mem_distinct [DecidableEq I] (i : I) (xs : List I) :
    i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => exact Iff.rfl
  | cons j xs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun x => x.elim (fun eq => eq.symm ▸ h) id⟩
    rw [List.mem_cons,ih,List.mem_cons]

def groups [DecidableEq C] [DecidableEq E] (ids : List I) :=
  distinct (ids.map (index refs))

theorem cover [DecidableEq C] [DecidableEq E] (ids : List I) (all : ∀ i, i ∈ ids)
    (s : Slot refs) : s ∈ groups refs ids := by
  obtain ⟨k,i,h⟩ := s
  exact (mem_distinct ..).mpr (List.mem_map.mpr ⟨i,all i,Subtype.eq h⟩)

def number (s : Slot refs) : Paragraph := s.val.1.val

theorem original (i : I) : entry (number refs (index refs i)) = entry (refs i).number :=
  same_entry (refs i).number

end Obligations.Audit.RegistryIdentity
