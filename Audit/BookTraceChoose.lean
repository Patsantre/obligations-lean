import Audit.BookTraceUpdate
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
noncomputable def sources (i : D) := (ts i).start

local notation "A" => addOpen (sources ts)
local notation "L" => retainLocks (P := Party) (r := r) (fun i => held i = true)

theorem readyFiles : Catalog.ready A L :=
  extended_ready _ _ ⟨fun i => (ts i).matched.anchor,fun i _ => (ts i).matched.movable⟩

def exactSource : D ⊕ OpenFile Party r → Origin.Source Party r → Prop
  | .inl i,b => (ts i).generated b
  | .inr _,_ => True

theorem chooseFiles (joint : uniform A L) (i : D ⊕ OpenFile Party r) :
    ∃ b, exactSource ts i b ∧ retains A L i b ∧ reflects b (byFacts (derive A L)) := by
  have data := readyFiles ts held
  obtain ⟨court,bank⟩ := (Catalog.exact A L data).mp joint
  cases i with
  | inr j =>
    obtain ⟨b,h⟩ := Catalog.realize A L data court bank (.inr j)
    exact ⟨b,trivial,h⟩
  | inl j =>
    let k : D ⊕ OpenFile Party r := .inl j
    let x := (derive A L).court (courtFacts ((A) k))
    obtain ⟨b,exactBuild,frame,eq,still⟩ :=
      (ts j).choose_exact x (permitted_amount A L data court k)
    have fixed : frozen A L k → b = (A) k :=
      fun h => still (eq.trans (keep_award A L court k h).symm)
    refine ⟨b,exactBuild,⟨frame,fixed,still⟩,?_,legal_share A L bank k b frame⟩
    rw [frame.ref]
    exact eq

end OriginTrace
end Obligations.Audit.BookFill.Intake
