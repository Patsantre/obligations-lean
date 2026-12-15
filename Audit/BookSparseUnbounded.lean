import Audit.BookSparseSequence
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

theorem raw_exact :
    together105 (fileAt n ∘ ix) P B k ↔ ∃ m, m ≤ last n ∧ ∀ i, ix i ≠ m := by
  rw [← exact n ix P B k]
  constructor
  · rintro ⟨es,h,w⟩
    have eq : es = E := funext fun i =>
      Option.some.inj (((parse_exact ..).mpr (h i)).symm.trans (real n (ix i)))
    rwa [eq] at w
  exact fun h => ⟨_,fun i => (parse_exact ..).mp (real n (ix i)),h⟩

theorem missing_value (xs : List Nat) : ∃ m, m ≤ xs.length ∧ m ∉ xs := by
  suffices ∀ len : Nat, ∀ ys : List Nat, ys.length = len → ∃ m, m ≤ len ∧ m ∉ ys from
    this xs.length xs rfl
  intro len
  induction len with
  | zero =>
    intro ys e
    cases ys with
    | nil => exact ⟨0,Nat.le_refl _,by simp⟩
    | cons => contradiction
  | succ len ih =>
    rintro (_|⟨a,ys⟩) eq
    · contradiction
    have size : ys.length = len := Nat.succ.inj eq
    let drop := fun y : Nat => if y ≤ a then y else y-1
    obtain ⟨m,small,miss⟩ := ih (ys.map drop) (by simp [size])
    let v := if m < a then m else m+1
    refine ⟨v,by dsimp only [v]; split <;> omega,?_⟩
    intro mem
    rcases List.mem_cons.mp mem with e|tail
    · dsimp only [v] at e
      split at e <;> omega
    apply miss
    refine List.mem_map.mpr ⟨v,tail,?_⟩
    dsimp only [drop,v]
    split <;> split <;> omega

theorem no_bound :
    ¬together105 (fileAt n) P B k ∧
    ∀ xs : List Nat, xs.length ≤ last n →
      together105 (fun i : {j // j ∈ xs} => fileAt n i.val) P B k := by
  constructor
  · intro h
    obtain ⟨m,_,miss⟩ := (raw_exact n id P B k).mp h
    exact miss m rfl
  intro xs size
  obtain ⟨m,le,miss⟩ := missing_value xs
  exact (raw_exact n (fun i : {j // j ∈ xs} => i.val) P B k).mpr
    ⟨m,Nat.le_trans le size,fun i eq => miss (eq ▸ i.property)⟩

end Long
end Payments
end Obligations.Audit.BookFill.Sparse
