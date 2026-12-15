import Audit.BookTraceChoose
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

open Versions.Catalog
variable {r : Profile} {D : Type _} {fs : D → Desk.Form Party Bank}
  (ts : ∀ i, File (fs i) r) (held : D → Bool)
local notation "A" => addOpen (sources ts)
local notation "L" => retainLocks (P := Party) (r := r) (fun i => held i = true)

def strict :=
  ∃ (next : D ⊕ OpenFile Party r → Origin.Source Party r) (f : Identity.Question → Identity.Reply),
    sound f ∧ (∀ i, exactSource ts i (next i) ∧ retains A L i (next i)) ∧
    ∀ (I : Type) (use : I → D ⊕ OpenFile Party r),
      settlement ((A) ∘ use) ((L) ∘ use) (next ∘ use) ∧ certifiedBy (next ∘ use) f

theorem strict_exact : strict ts held ↔ uniform A L := by
  constructor
  · rintro ⟨next,f,h,ok,all⟩
    exact ⟨next,f,h,fun i => (ok i).2,all⟩
  intro joint
  obtain ⟨f,good,all⟩ := all_collections Party r (derive A L)
  let next := fun i => (chooseFiles ts held joint i).choose
  have spec (i) := (chooseFiles ts held joint i).choose_spec
  refine ⟨next,f,good,fun i => ⟨(spec i).1,(spec i).2.1⟩,?_⟩
  intro I use
  have cert := all I (next ∘ use) (fun i => (spec (use i)).2.2)
  have combined := law_implies_combined _ ((certified_exact _).mpr ⟨f,good,cert⟩)
  exact ⟨⟨fun i => (spec (use i)).2.1.1,fun i h => (spec (use i)).2.1.2.1 (.inl h),
    fun i => (spec (use i)).2.1.2.2,combined⟩,cert⟩

noncomputable def world (i : D) : Desk.World Party Bank r :=
  ⟨fs i,held i,(ts i).packet,(ts i).data.result,(ts i).start,(ts i).original,(ts i).matched⟩

theorem by_rows : strict ts held ↔
    ∀ i j, compatibleRows (Intake.row (ts i).packet (held i)) (Intake.row (ts j).packet (held j)) :=
  (strict_exact ts held).trans (Desk.World.exact (world ts held))

end OriginTrace
end Obligations.Audit.BookFill.Intake
