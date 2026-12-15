import Audit.RegistryIdentityProof

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}

inductive Axis where
  | plain | notice | wire | exchange | deposit | minimum | priority | clause | accord
  deriving DecidableEq

def axis : Paragraph → Axis
  | ⟨.performance,⟨3,_⟩⟩ => .notice
  | ⟨.performance,⟨9,_⟩⟩ => .wire
  | ⟨.performance,⟨10,_⟩⟩ => .exchange
  | ⟨.performance,⟨23,_⟩⟩ => .deposit
  | ⟨.security,⟨4,_⟩⟩ => .minimum
  | ⟨.security,⟨9,_⟩⟩ => .priority
  | ⟨.security,⟨15,_⟩⟩ => .clause
  | ⟨.termination,⟨0,_⟩⟩ | ⟨.termination,⟨2,_⟩⟩ => .accord
  | _ => .plain

def Kind : Axis → Type
  | .plain => Unit
  | .notice => UnilateralConsistency.Reading
  | .wire => WireConsistency.Reading
  | .exchange => CurrencyConsistency.Reading
  | .deposit => Deposit.IncomeReading
  | .minimum => Penalty.MinimumUnitReading
  | .priority => Surety.Priority
  | .clause => IndependentGuarantee.AssignmentClause
  | .accord => AccordDischargeConsistency.Reading

set_option maxHeartbeats 3200000 in
theorem typed (p : Paragraph) (args : (entry p).schema.Parameters) :
    (instanceAt p args).Reading = Kind (axis p) := by
  rcases p with ⟨c,n,h⟩
  cases c <;> simp only [count] at h
  · rcases n with _|_|_|_|_|_|n <;> first | rfl | omega
  · rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | rfl | omega
  · rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | rfl | omega
  · rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | rfl | omega
  · rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | rfl | omega
  · rcases n with _|_|_|_|_|_|_|_|_|_|_|_|_|n <;> first | rfl | omega

end Obligations.Audit.BookReadings
