import Audit.BookBankPosition
namespace Obligations.Audit.BookBank
open Consistency Composition IndependentGuarantee
open Surety (Moment)
variable {P : Type} [DecidableEq P]

theorem registered :
    Paragraphs.Specializes (IndependentGuaranteeConsistency.guaranteeModel (K := String) (P := P))
      (Paragraphs.entry ⟨.security,12⟩).statement ∧
    Paragraphs.Specializes (IndependentGuaranteeConsistency.guaranteeModel (K := String) (P := P))
      (Paragraphs.entry ⟨.security,13⟩).statement ∧
    Paragraphs.Specializes (IndependentGuaranteeConsistency.revisionModel (K := String) (P := P))
      (Paragraphs.entry ⟨.security,14⟩).statement ∧
    Paragraphs.Specializes (IndependentGuaranteeConsistency.Assignment.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,15⟩).statement ∧
    Paragraphs.Specializes (GuaranteeReleaseConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,16⟩).statement ∧
    Paragraphs.Specializes (GuaranteePacketConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,17⟩).statement ∧
    Paragraphs.Specializes (GuaranteePacketConsistency.model (K := String) (P := P))
      (Paragraphs.entry ⟨.security,18⟩).statement ∧
    Paragraphs.Specializes GuaranteeLossConsistency.model
      (Paragraphs.entry ⟨.security,19⟩).statement ∧
    Paragraphs.Specializes (GuaranteeResponseConsistency.holdModel (K := String) (P := P))
      (Paragraphs.entry ⟨.security,20⟩).statement ∧
    Paragraphs.Specializes GuaranteeResponseConsistency.Liability.chargeModel
      (Paragraphs.entry ⟨.security,21⟩).statement ∧
    Paragraphs.Specializes GuaranteeTerminationConsistency.model
      (Paragraphs.entry ⟨.security,22⟩).statement ∧
    Paragraphs.Specializes GuaranteeCoverConsistency.model
      (Paragraphs.entry ⟨.security,23⟩).statement := by
  repeat first | exact .direct | apply Paragraphs.Specializes.typeArg |
    apply Paragraphs.Specializes.arg | constructor

end Obligations.Audit.BookBank
