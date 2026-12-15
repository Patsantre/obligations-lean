import Audit.BookIntakeScreen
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

def complete :=
  ∃ src : I → Source Party r, (∀ i, ∃ v, Matches (zs i) v (src i)) ∧
    Catalog.uniform (Catalog.addOpen src) (Catalog.retainLocks Lock)

theorem from_rows (cover : ∀ i, i ∈ ids) (src : I → Source Party r)
    (data : ∀ i, ∃ v, Matches (zs i) v (src i)) :
    Catalog.diagnose Rows ids = none ↔
      Catalog.uniform (Catalog.addOpen src) (Catalog.retainLocks Lock) := by
  have matchAt (i) := (data i).choose_spec
  have ready : Catalog.ready src Lock :=
    ⟨fun i => (matchAt i).anchor,fun i _ => (matchAt i).movable⟩
  have rows : (Rows) = (fun i => Catalog.row (src i) (held i)) :=
    funext fun i => row_exact _ (matchAt i) _
  rw [rows,Catalog.extended_check src held ready ids cover]

theorem complete_iff (cover : ∀ i, i ∈ ids)
    (localOK : ∀ i, LocalChecks (zs i)) (read : ∀ i, (zs i).q.reading = r) :
    screen zs held ids = none ↔ complete zs held r := by
  rw [screen_exact zs held ids cover]
  constructor
  · rintro ⟨all,h⟩
    have result (i) := (admission _ (localOK i) (read i)).mp (all i)
    let src := fun i => (result i).choose_spec.choose
    have data (i) : ∃ v, Matches (zs i) v (src i) :=
      ⟨_,(result i).choose_spec.choose_spec⟩
    exact ⟨src,data,(from_rows zs held ids r cover src data).mp h⟩
  rintro ⟨src,data,law⟩
  refine ⟨?_,(from_rows zs held ids r cover src data).mpr law⟩
  intro i
  obtain ⟨v,h⟩ := data i
  exact (admission _ (localOK i) (read i)).mpr ⟨v,src i,h⟩

theorem sarbash105 (cover : ∀ i, i ∈ ids)
    (localOK : ∀ i, LocalChecks (zs i)) (read : ∀ i, (zs i).q.reading = sarbash) :
    screen zs held ids = none ↔ complete zs held sarbash :=
  complete_iff zs held ids sarbash cover localOK read

end Obligations.Audit.BookFill.Intake
