import Audit.BookIntakeCompact
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] {r : Profile}

structure World (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] (r : Profile) where
  inputForm : Form Party Bank
  held : Bool
  packet : Packet Party Bank
  result : Result String Party
  source : Origin.Source Party r
  original : describes inputForm (strip packet)
  matchesSource : Matches packet result source

namespace World
variable (w : World Party Bank r)

def facts := row w.packet w.held

theorem computed : summarize w.inputForm w.held r = some w.facts :=
  (summary_exact _ _ _ _).mpr ⟨w.packet,⟨w.original,w.result,w.source,w.matchesSource⟩,rfl⟩

theorem source_facts : w.facts = Catalog.row w.source w.held :=
  row_exact _ w.matchesSource _

variable {D : Type _} (ws : D → World Party Bank r)
local notation "S" => fun i => World.source (ws i)
local notation "L" => fun i => World.held (ws i) = true

def jointly := Catalog.uniform (Catalog.addOpen S) (Catalog.retainLocks L)

theorem exact : jointly ws ↔ ∀ i j, Catalog.compatibleRows (ws i).facts (ws j).facts := by
  have ready : Catalog.ready S L :=
    ⟨fun i => (ws i).matchesSource.anchor,fun i _ => (ws i).matchesSource.movable⟩
  rw [jointly,Catalog.extension _ _ ready,Catalog.exact _ _ ready]
  simp only [source_facts]
  let two := fun i j (b : Bool) => if b then j else (i : D)
  have link (i j) := Catalog.rows_exact ((S) ∘ two i j) ((fun k => (ws k).held) ∘ two i j)
    (fun b => ready.1 _)
  constructor
  · rintro ⟨court,bank⟩ i j
    exact (link i j).mpr ⟨fun a b => court _ _,fun a b => bank _ _⟩ false true
  intro good
  have localOK (i j) := (link i j).mp (fun a b => good (two i j a) (two i j b))
  exact ⟨fun i j => (localOK i j).1 false true,fun i j => (localOK i j).2 false true⟩

end World
end Desk
end Obligations.Audit.BookFill.Intake
