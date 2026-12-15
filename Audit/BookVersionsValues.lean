import Audit.BookVersionsScan
namespace Obligations.Audit.BookFill.Versions
open Consistency Composition BookReadings BookChronology Identity Documents
open ParagraphFields BookPropagation
variable {P I : Type} [DecidableEq P] {r : Profile}

variable [DecidableEq I] (docs : I → Inputs) (link : I → I → Topic → Bool)
local notation "Rows" => menus docs link
local notation "Conn" => fun i j k => link i j k = true
variable (ids : List I) (cover : ∀ i, i ∈ ids)
local notation "Ks" => keys ids

def remaining := cached ids Ks Rows (bound Rows ids)
def values (k : Cell I) := (remaining docs link ids k.1).map (fun x => (x k).getD 0)

theorem own (k : Cell I) (x : Line I) (h : x ∈ menus docs link k.1) :
    x k = some ((x k).getD 0) := by
  obtain ⟨v,_,rfl⟩ := (member ..).mp h
  simp [line]

theorem values_exact (all : ∀ i, i ∈ ids) (k : Cell I) (v : Nat) :
    v ∈ values docs link ids k ↔ survives Rows k v := by
  have rest (x) : x ∈ remaining docs link ids k.1 ↔ x ∈ menus docs link k.1 ∧
      respects (survives Rows) x := by
    rw [remaining,cached_eq,prune_exact _ _ _ all (covers ids all)]
    exact ⟨fun h => ⟨h.1,(final_row Rows ids all _ x h.1).mpr h.2⟩,
      fun h => ⟨h.1,(final_row Rows ids all _ x h.1).mp h.2⟩⟩
  rw [values,List.mem_map]
  constructor
  · rintro ⟨x,m,rfl⟩
    obtain ⟨h,ok⟩ := (rest x).mp m
    exact ok k _ (own docs link k x h)
  intro h
  obtain ⟨x,m,ok,e⟩ := stable Rows k v h k.1
  exact ⟨x,(rest x).mpr ⟨m,ok⟩,(e _ (own docs link k x m)).symm⟩

def least : List Nat → Nat
  | [] => 0
  | [n] => n
  | n::m::tail => min n (least (m::tail))

theorem least_eq (xs : List Nat) (v : Nat) (hit : v ∈ xs) (low : ∀ u ∈ xs, v ≤ u) :
    least xs = v := by
  match xs with
  | [] => cases hit
  | [n] => simp at hit; exact hit.symm
  | n::m::tail =>
    rw [least]
    rcases List.mem_cons.mp hit with rfl | h
    · have ge (ys : List Nat) (z : Nat) (bound : ∀ u ∈ z::ys, v ≤ u) : v ≤ least (z::ys) := by
        induction ys generalizing z with
        | nil => exact bound z (.head _)
        | cons a ys ih =>
          rw [least]
          exact Nat.le_min.mpr ⟨bound z (.head _),ih a (fun u hit => bound u (.tail _ hit))⟩
      exact Nat.min_eq_left (ge tail m (fun u hit => low u (.tail _ hit)))
    rw [least_eq (m::tail) v h (fun u hit => low u (.tail _ hit))]
    exact Nat.min_eq_right (low n (.head _))

end Obligations.Audit.BookFill.Versions
