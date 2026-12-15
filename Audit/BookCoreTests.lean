import Audit.BookCoreDistinct
namespace Obligations.Audit.BookCore
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

abbrev Line := Report Unit (fun _ => Nat)

def alternatives (n : Nat) : List Line :=
  (([0,1,2] : List Nat).filter fun i => n / 2 ^ i % 2 == 1).map fun i _ => some i

def sample (a b c d : Nat) : Paragraph → List Line
  | ⟨.security,⟨4,_⟩⟩ => alternatives a
  | ⟨.security,⟨11,_⟩⟩ => alternatives b
  | ⟨.security,⟨19,_⟩⟩ => alternatives c
  | ⟨.security,⟨21,_⟩⟩ => alternatives d
  | _ => [fun _ => none]

def four : List Paragraph := [⟨.security,4⟩,⟨.security,11⟩,⟨.security,19⟩,⟨.security,21⟩]

def trial (a b c d : Nat) :=
  ((diagnose (testRows [()] (sample a b c d)) four).getD []).map fun q => q.2.val + 1

theorem triple : trial 3 5 6 7 = [5,12,20] := by decide
theorem pair : trial 3 5 6 1 = [20,22] := by decide
theorem compatible : trial 3 5 7 1 = [] := by decide
theorem empty : trial 0 7 7 7 = [5] := by decide

end Obligations.Audit.BookCore
