import Audit.BookIntakeRegister
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


namespace Desk
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] {r : Profile}

variable {D : Type _} (ws : D → World Party Bank r)

def faithful (k : Register) :=
  (∀ a x, k.court a = some x ↔ ∃ i, (ws i).facts.hearing = a ∧ (ws i).facts.award = some x) ∧
  (∀ a x, k.bank a = some x ↔ ∃ i, (ws i).facts.loss = a ∧ (ws i).facts.amount = some x)

theorem covered (k : Register) (h : faithful ws k) (i : D) : recordedBy k (ws i).facts :=
  ⟨fun x e => (h.1 _ x).mpr ⟨i,rfl,e⟩,fun x e => (h.2 _ x).mpr ⟨i,rfl,e⟩⟩

theorem faithful_exact : World.jointly ws ↔ ∃ k, faithful ws k := by
  rw [World.exact]
  constructor
  · intro ok
    obtain ⟨a,ha⟩ := registry (fun i => (ws i).facts.hearing) (fun i => (ws i).facts.award)
      (fun i j => (ok i j).1)
    obtain ⟨b,hb⟩ := registry (fun i => (ws i).facts.loss) (fun i => (ws i).facts.amount)
      (fun i j => (ok i j).2)
    exact ⟨⟨a,b⟩,ha,hb⟩
  rintro ⟨k,h⟩ i j
  exact together (covered ws k h i) (covered ws k h j)

abbrev Recorded (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] (r : Profile) (k : Register) :=
  { w : World Party Bank r // recordedBy k w.facts }

theorem simultaneous (k : Register) (profile : Profile) :
    World.jointly (fun w : Recorded Party Bank profile k => w.val) :=
  (World.exact _).mpr (fun i j => together i.property j.property)

theorem all105 (k : Register) :
    World.jointly (fun w : Recorded Party Bank sarbash k => w.val) :=
  simultaneous k sarbash

end Desk
end Obligations.Audit.BookFill.Intake
