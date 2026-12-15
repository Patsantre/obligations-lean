import Audit.BookTraceVariation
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


def bankExample (i : Bool) := Desk.input (strip (Examples.pair 15 17 18 i)) 0

theorem row_bank (i : Bool) :
    Desk.summarize (bankExample i) false sarbash = some (Desk.observedWorld i).facts :=
  (Desk.observedWorld i).computed

theorem one_bank (i : Bool) :
    reconstructed (fun _ : Unit => bankExample i) (fun _ => false) sarbash := by
  apply (from_documents _ _ _).mpr
  intro _ _
  rw [row_bank,Desk.agrees_exact]
  exact ⟨fun _ _ _ a b => Option.some.inj (a.symm.trans b),
    fun _ _ _ a b => Option.some.inj (a.symm.trans b)⟩

theorem strict_bank_failure : ¬reconstructed bankExample (fun _ => false) sarbash := by
  intro ok
  apply Desk.bank_incompatible
  apply (Desk.World.exact _).mpr
  intro i j
  have h := (from_documents _ _ _).mp ok i j
  rw [row_bank,row_bank,Desk.agrees_exact] at h
  exact h

theorem strict_bank_screen : Desk.compact bankExample (fun _ => false) sarbash [false,true] = false := by
  cases h : Desk.compact bankExample (fun _ => false) sarbash [false,true] with
  | false => rfl
  | true => exact (strict_bank_failure ((primary105 _ _ _ (by intro i; cases i <;> simp)).mp h)).elim

end OriginTrace
end Obligations.Audit.BookFill.Intake
