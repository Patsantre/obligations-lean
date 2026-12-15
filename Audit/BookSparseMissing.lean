import Audit.BookSparseLong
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

theorem apart (m : Nat) (within : m ≤ last n) (skip : ∀ i, ix i ≠ m) :
    criterion E := by
  let amount := fun i => if ix i < m then 0 else 8
  refine ⟨⟨fun _ => rfl,?_⟩,(intervals_exact ..).mp ⟨amount,?_,?_⟩⟩
  · intro i j k off _
    cases k <;> first | rfl | contradiction
  · intro i
    have ne := skip i
    simp only [low,high,minimum,maximum,Function.comp_apply,part,amount]
    repeat' first | omega | split
  intro i j e
  have d := adjacent n ix i j e
  have a := skip i
  have b := skip j
  dsimp only [amount]
  split <;> split <;> omega

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

theorem exact :
    compatible E P B k ↔ ∃ m, m ≤ last n ∧ ∀ i, ix i ≠ m := by
  rw [together]
  constructor
  · intro good
    apply Classical.byContradiction
    intro no
    apply obstruction n ix _ good
    intro m bound
    apply Classical.byContradiction
    intro bad
    exact no ⟨m,bound,fun i e => bad ⟨i,e⟩⟩
  rintro ⟨m,w,h⟩
  exact apart n ix m w h

theorem all_fail : ¬compatible (part n) P B k := by
  rw [together]
  exact obstruction n id (fun i _ => ⟨i,rfl⟩)

theorem every_deletion (m : Nat) (bound : m ≤ last n) :
    compatible (fun x : {i : Nat // i ≠ m} => part n x.val) P B k :=
  (exact n (fun x : {i : Nat // i ≠ m} => x.val) P B k).mpr
    ⟨m,bound,fun x => x.property⟩
end Long
end Payments
end Obligations.Audit.BookFill.Sparse
