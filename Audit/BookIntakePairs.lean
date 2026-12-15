import Audit.BookIntakeReading
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open Origin Versions
variable {Bank I : Type} [DecidableEq Bank] (zs : I → Packet Party Bank)
  (held : I → Bool) (r : Profile)
local notation "Rows" => fun i => row (zs i) (held i)
local notation "Lock" => fun i => held i = true

theorem arbitrary (src : I → Source Party r) (data : ∀ i, ∃ v, Matches (zs i) v (src i)) :
    Catalog.uniform (Catalog.addOpen src) (Catalog.retainLocks Lock) ↔
      ∀ i j, Catalog.compatibleRows ((Rows) i) ((Rows) j) := by
  have matchAt (i) := (data i).choose_spec
  have ready : Catalog.ready src Lock :=
    ⟨fun i => (matchAt i).anchor,fun i _ => (matchAt i).movable⟩
  have rows : (Rows) = (fun i => Catalog.row (src i) (held i)) :=
    funext fun i => row_exact _ (matchAt i) _
  rw [Catalog.extension src _ ready,Catalog.exact src _ ready,← Catalog.rows_exact src held ready.1]
  simp only [← show ∀ i, (Rows) i = Catalog.row (src i) (held i) from fun i => congrFun rows i]

theorem characterization :
    complete zs held r ↔
      (∀ i, ∃ v, ∃ s : Source Party r, Matches (zs i) v s) ∧
      (∀ i j, Catalog.compatibleRows ((Rows) i) ((Rows) j)) := by
  constructor
  · rintro ⟨src,data,policy⟩
    exact ⟨fun i => ⟨_,src i,(data i).choose_spec⟩,(arbitrary zs held r src data).mp policy⟩
  rintro ⟨ok,compatible⟩
  let src := fun i => (ok i).choose_spec.choose
  have data (i) : ∃ v, Matches (zs i) v (src i) := ⟨_,(ok i).choose_spec.choose_spec⟩
  exact ⟨src,data,(arbitrary zs held r src data).mpr compatible⟩

theorem restrict {J : Type} (use : J → I) (ok : complete zs held r) :
    complete (zs ∘ use) (held ∘ use) r := by
  obtain ⟨a,b⟩ := (characterization zs held r).mp ok
  exact (characterization _ _ _).mpr ⟨fun i => a (use i),fun i j => b (use i) (use j)⟩

theorem pairs :
    complete zs held r ↔ ∀ i j, complete (zs ∘ Catalog.couple i j) (held ∘ Catalog.couple i j) r := by
  refine ⟨fun h i j => restrict _ _ _ _ h,?_⟩
  intro h
  have ok (i j) := (characterization _ _ _).mp (h i j)
  exact (characterization _ _ _).mpr ⟨fun i => (ok i i).1 false,fun i j => (ok i j).2 false true⟩

end Obligations.Audit.BookFill.Intake
