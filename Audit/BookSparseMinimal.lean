import Audit.BookSparseUnbounded
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Long
variable (n : Nat)
variable (ix : I → Nat)
local notation "E" => part n ∘ ix

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

abbrev Position (n : Nat) := Fin (last n + 1)
def finite (j : Position n) := fileAt n j.val

theorem minimal :
    ¬together105 (finite n) P B k ∧
    ∀ (J : Type) (pick : J → Position n),
      together105 (finite n ∘ pick) P B k ↔ ∃ z, ∀ j, pick j ≠ z := by
  constructor
  · intro h
    obtain ⟨m,le,miss⟩ := (raw_exact n (fun i : Position n => i.val) P B k).mp h
    exact miss ⟨m,Nat.lt_succ_of_le le⟩ rfl
  intro J pick
  refine (raw_exact n (fun j => (pick j).val) P B k).trans ?_
  constructor
  · rintro ⟨m,le,miss⟩
    exact ⟨⟨m,Nat.lt_succ_of_le le⟩,fun j eq => miss j (congrArg Fin.val eq)⟩
  rintro ⟨z,miss⟩
  exact ⟨z.val,Nat.le_of_lt_succ z.isLt,fun j eq => miss j (Fin.ext eq)⟩

theorem small (xs : List (Position n)) (size : xs.length ≤ last n) :
    together105 (fun i : {j // j ∈ xs} => finite n i.val) P B k := by
  obtain ⟨m,le,miss⟩ := missing_value (xs.map Fin.val)
  rw [List.length_map] at le
  refine ((minimal n P B k).2 _ (fun i : {j // j ∈ xs} => i.val)).mpr
    ⟨⟨m,Nat.lt_succ_of_le (Nat.le_trans le size)⟩,?_⟩
  intro i eq
  exact miss (List.mem_map.mpr ⟨i.val,i.property,congrArg Fin.val eq⟩)
end Long
end Payments
end Obligations.Audit.BookFill.Sparse
