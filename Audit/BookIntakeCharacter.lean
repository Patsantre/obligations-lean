import Audit.BookIntakeSummary
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
variable {Bank I : Type} [DecidableEq Bank]
set_option maxHeartbeats 600000

variable (zs : I → Form Party Bank) (held : I → Bool) (r : Profile)

open Versions
local notation "F" => fun i => summarize (zs i) (held i) r

def consistent (f : I → Option Catalog.Row) :=
  ∃ rows : I → Catalog.Row, (∀ i, f i = some (rows i)) ∧ ∀ i j, Catalog.compatibleRows (rows i) (rows j)

theorem criterion : solution zs held r ↔ consistent F := by
  constructor
  · rintro ⟨ds,links,ps,same,h⟩
    obtain ⟨localOK,pairsOK⟩ := (characterization ps held r).mp h
    refine ⟨fun i => row (ps i) (held i),?_,pairsOK⟩
    intro i
    exact (summary_exact _ _ _ _).mpr ⟨ps i,⟨by rw [same]; exact links i,localOK i⟩,rfl⟩
  rintro ⟨rows,done,ok⟩
  have data (i) := (summary_exact _ _ _ _).mp (done i)
  let ps := fun i => (data i).choose
  have info (i) : fits (zs i) r (ps i) ∧ row (ps i) (held i) = rows i :=
    (data i).choose_spec
  refine ⟨strip ∘ ps,fun i => (info i).1.1,ps,fun _ => rfl,?_⟩
  apply (characterization _ _ _).mpr
  refine ⟨fun i => (info i).1.2,?_⟩
  intro i j
  simp only [(info i).2,(info j).2]
  exact ok i j

end Desk
end Obligations.Audit.BookFill.Intake
