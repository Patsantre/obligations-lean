import Audit.BookIntakeAdmission
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open Origin Versions
variable {Bank I : Type} [DecidableEq Bank] (zs : I → Packet Party Bank)
  (held : I → Bool) (ids : List I) (r : Profile)
local notation "Rows" => fun i => row (zs i) (held i)
local notation "Lock" => fun i => held i = true

def badInput := Catalog.firstHit (fun i => if passes (zs i) then none else some i) ids

def screen : Option (I ⊕ Catalog.Conflict I) :=
  match badInput zs ids with
  | some i => some (.inl i)
  | none => (Catalog.diagnose Rows ids).map Sum.inr

theorem bad_spec :
    match badInput zs ids with
    | none => ∀ i, i ∈ ids → passes (zs i) = true
    | some i => i ∈ ids ∧ passes (zs i) = false := by
  let f := fun i => if passes (zs i) then none else some i
  have spec := Catalog.hits f ids
  change match Catalog.firstHit f ids with
    | none => ∀ i, i ∈ ids → passes (zs i) = true
    | some i => i ∈ ids ∧ passes (zs i) = false
  cases h : Catalog.firstHit f ids <;> rw [h] at spec
  · intro i mem
    have e := spec i mem
    cases t : passes (zs i) <;> simp [f,t] at e ⊢
  obtain ⟨j,mem,e⟩ := spec
  cases t : passes (zs j) <;> simp [f,t] at e
  subst_vars
  exact ⟨mem,t⟩

theorem screen_exact (cover : ∀ i, i ∈ ids) :
    screen zs held ids = none ↔
      (∀ i, passes (zs i) = true) ∧ Catalog.diagnose Rows ids = none := by
  have spec := bad_spec zs ids
  unfold screen
  cases h : badInput zs ids <;> rw [h] at spec
  · have all := fun i => spec i (cover i)
    simp [all]
  rename_i i
  have bad : ¬∀ j, passes (zs j) = true := fun good => Bool.noConfusion (spec.2.symm.trans (good i))
  simp [bad]

end Obligations.Audit.BookFill.Intake
