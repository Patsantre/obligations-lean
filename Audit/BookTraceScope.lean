import Audit.BookTraceRegression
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

variable {D : Type _} (fs : D → Desk.Form Party Bank) (held : D → Bool) (r : Profile)

def inRegister (k : Desk.Register) (f : Desk.Form Party Bank) (held : Bool) :=
  ∃ x, Desk.summarize f held r = some x ∧ Desk.recordedBy k x

theorem coherent (k : Desk.Register) (ok : ∀ i, inRegister r k (fs i) (held i)) :
    reconstructed fs held r := by
  apply (from_documents _ _ _).mpr
  intro i j
  obtain ⟨x,read,a⟩ := ok i
  obtain ⟨y,read',b⟩ := ok j
  rw [read,read',Desk.agrees_exact]
  exact Desk.together a b

theorem characterization :
    reconstructed fs held r ↔ ∃ k, ∀ i, inRegister r k (fs i) (held i) := by
  constructor
  · rintro ⟨ts,joint⟩
    have family : Desk.World.jointly (world ts held) := (strict_exact ts held).mp joint
    obtain ⟨k,h⟩ := (Desk.faithful_exact _).mp family
    exact ⟨k,fun i => ⟨_,(ts i).real _,Desk.covered _ k h i⟩⟩
  rintro ⟨k,ok⟩
  exact coherent _ _ _ k ok

abbrev Domain (Party Bank : Type) [DecidableEq Party] [DecidableEq Bank] (r : Profile) (k : Desk.Register) :=
  {p : Desk.Form Party Bank × Bool // inRegister r k p.1 p.2}

theorem all105 (k : Desk.Register) :
    reconstructed (fun w : Domain Party Bank sarbash k => w.val.1) (fun w => w.val.2) sarbash :=
  coherent _ _ _ k (fun w => w.property)

theorem no_override : ¬∃ k, ∀ (i : Nat × Bool), inRegister sarbash k (Examples.paperwork i) true := by
  rintro ⟨k,ok⟩
  exact retained_conflict (coherent _ _ _ k ok)

end OriginTrace
end Obligations.Audit.BookFill.Intake
