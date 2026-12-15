import Audit.BookIntakeCatalog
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

theorem rejected (i : I) (hit : screen zs held ids = some (.inl i)) :
    i ∈ ids ∧ ¬∃ v, ∃ s : Source Party r, Matches (zs i) v s := by
  have spec := bad_spec zs ids
  unfold screen at hit
  cases h : badInput zs ids <;> rw [h] at spec hit
  · cases u : Catalog.diagnose Rows ids <;> simp [u] at hit
  cases hit
  refine ⟨spec.1,?_⟩
  rintro ⟨v,s,m⟩
  have b := source_bounds s
  rw [m.bank,m.observed] at b
  exact Bool.noConfusion (spec.2.symm.trans ((passes_exact _).mpr ⟨v,m.input,b⟩))

theorem conflict (i j : I) (c : Catalog.Clash) (hit : screen zs held ids = some (.inr (i,j,c))) :
    i ∈ ids ∧ j ∈ ids ∧ i ≠ j ∧ Catalog.evidence ((Rows) i) ((Rows) j) c ∧
    ∀ src : I → Source Party r, (∀ k, ∃ v, Matches (zs k) v (src k)) →
      ¬reconciled (src ∘ Catalog.couple i j) ((Lock) ∘ Catalog.couple i j) := by
  unfold screen at hit
  cases err : badInput zs ids <;> rw [err] at hit
  case some => simp at hit
  case none =>
    cases h : Catalog.diagnose Rows ids <;> rw [h] at hit
    · contradiction
    cases hit
    have d := Catalog.diagnosis Rows ids
    rw [h] at d
    refine ⟨d.1,d.2.1,?_,d.2.2,?_⟩
    · rintro rfl
      exact Catalog.incompatible d.2.2
        ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
         fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩
    intro src data
    have rows : (Rows) = (fun k => Catalog.row (src k) (held k)) :=
      funext fun k => row_exact _ (data k).choose_spec _
    rw [rows] at h
    exact (Catalog.certified_failure src held (fun k => (data k).choose_spec.anchor) ids i j c h).2.2.2.2

end Obligations.Audit.BookFill.Intake
