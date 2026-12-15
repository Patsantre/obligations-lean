import Audit.BookTraceScope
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


open Examples

def changedPacket (i : (Nat × Bool) × Nat) : Packet String Nat :=
  {series i.1 with other := i.2}

def forms (i : (Nat × Bool) × Nat) := Desk.input (strip (changedPacket i)) 0

theorem documents (i : (Nat × Bool) × Nat) :
    Desk.describes (forms i) (strip (changedPacket i)) :=
  ⟨rfl,(originals i.1).2⟩

theorem varies : reconstructed forms (fun _ => false) sarbash := by
  obtain ⟨ts,joint⟩ := rebuilt_series
  have original (i) : (ts i).packet = series i := by
    have eq := Option.some.inj (((Desk.read_exact _ _).mpr (ts i).original).symm.trans
      ((Desk.read_exact _ _).mpr (originals i)))
    exact decode_unique _ _ eq rfl
  have compute (i : (Nat × Bool) × Nat) :
      Desk.summarize (forms i) false sarbash = some (Intake.row (ts i.1).packet false) := by
    have p : (ts i.1).replaceOther i.2 = changedPacket i := by
      unfold File.replaceOther changedPacket
      rw [original]
    have m := (ts i.1).projected i.2
    rw [p] at m
    apply (Desk.summary_exact _ _ _ _).mpr
    refine ⟨_,⟨documents i,_,_,m⟩,?_⟩
    rw [original]
    rfl
  apply (from_documents _ _ _).mpr
  intro i j
  rw [compute,compute,Desk.agrees_exact]
  exact (by_rows _ _).mp joint i.1 j.1

theorem retains_other (i : (Nat × Bool) × Nat) (t : File (forms i) sarbash)
    {s : Origin.Source String sarbash} (h : t.generated s) : s.book.other = i.2 := by
  have eq := Option.some.inj (((Desk.read_exact _ _).mpr t.original).symm.trans
    ((Desk.read_exact _ _).mpr (documents i)))
  rw [t.generated_other h,decode_unique _ _ eq rfl]
  rfl

end OriginTrace
end Obligations.Audit.BookFill.Intake
