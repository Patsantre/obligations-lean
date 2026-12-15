import Audit.BookTraceJoint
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

def reconstructed := ∃ ts : ∀ i, File (fs i) r, strict ts held

theorem from_documents :
    reconstructed fs held r ↔
      ∀ i j, Desk.agrees (Desk.summarize (fs i) (held i) r) (Desk.summarize (fs j) (held j) r) = true := by
  constructor
  · rintro ⟨ts,h⟩ i j
    rw [(ts i).real,(ts j).real,Desk.agrees_exact]
    exact (by_rows _ _).mp h i j
  intro valid
  have found (i : D) : Nonempty (File (fs i) r) := by
    have self := valid i i
    cases e : Desk.summarize (fs i) (held i) r with
    | none => simp [e,Desk.agrees] at self
    | some x =>
      obtain ⟨p,⟨original,v,s,m⟩,_⟩ := (Desk.summary_exact _ _ _ _).mp e
      exact file_of_match _ p original v s m
  let ts := fun i => Classical.choice (found i)
  refine ⟨ts,(by_rows _ _).mpr ?_⟩
  intro i j
  have h := valid i j
  rw [(ts i).real,(ts j).real,Desk.agrees_exact] at h
  exact h

theorem unique_inputs (a b : ∀ i, File (fs i) r) : a = b :=
  funext fun i => unique_file (fs i) (a i) (b i)

section
variable {I : Type} (zs : I → Desk.Form Party Bank) (lock : I → Bool)

theorem no_loss : reconstructed zs lock r ↔ Desk.solution zs lock r := by
  rw [from_documents,Desk.criterion,Desk.pairwise]

theorem primary105 (ids : List I) (cover : ∀ i, i ∈ ids) :
    Desk.compact zs lock sarbash ids = true ↔ reconstructed zs lock sarbash :=
  (Desk.compact_exact zs lock sarbash ids cover).trans (no_loss sarbash zs lock).symm
end

end OriginTrace
end Obligations.Audit.BookFill.Intake
