import Audit.BookTracePreserve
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

namespace File
variable {r : Profile} {f : Desk.Form Party Bank} (t : File f r)

def generated (s : Origin.Source Party r) :=
  ∃ (y : Option Nat) (ok : BookSanctions.allowed t.packet.q y), t.atChoice y ok = s

theorem same_choice (y : Option Nat) (ok : BookSanctions.allowed t.packet.q y)
    (e : y = t.start.penalty) : t.atChoice y ok = t.start := by
  have eq : y = t.selected := e.trans t.matched.choice
  clear e
  subst y
  rfl

theorem choose_exact (y : Option Nat) (ok : BookSanctions.allowed t.start.court y) :
    ∃ b, t.generated b ∧ Preserved t.start b ∧ b.penalty = y ∧
      (b.penalty = t.start.penalty → b = t.start) := by
  rw [t.matched.court] at ok
  have frame := t.updated y ok
  exact ⟨_,⟨y,ok,rfl⟩,frame.1,frame.2,fun e => t.same_choice y ok (frame.2.symm.trans e)⟩

theorem forced {s u : Origin.Source Party r} (x : t.generated s) (y : t.generated u)
    (eq : s.penalty = u.penalty) : s = u := by
  obtain ⟨a,ha,rfl⟩ := x
  obtain ⟨b,hb,rfl⟩ := y
  have ab := (t.updated a ha).2.symm.trans (eq.trans (t.updated b hb).2)
  subst b
  rfl

end File

end OriginTrace
end Obligations.Audit.BookFill.Intake
