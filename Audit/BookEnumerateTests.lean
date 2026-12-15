import Audit.BookEnumerateJoint
namespace Obligations.Audit.BookEnumerate
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open BookSanctionTests
def courtOptions (q : BookSanctions.Case String String) : List (Option Nat) :=
  outcomes ⟨.security,4⟩ PUnit.unit (BookSanctions.hearing q).assessment

theorem unfiled_exact (q : BookSanctions.Case String String) (v : BookSanctions.valid q)
    (before : q.terms.record = none) (x : Option Nat) :
    x ∈ courtOptions q ↔ BookSanctions.allowed q x :=
  (awardsFor_exact (BookSanctions.range q) x).trans (BookSanctions.unfiled q v before x).symm

theorem gap105 :
    courtOptions (ctx tiny) = [none] ∧ courtOptions alternate = [some 1] ∧
    (courtOptions (ctx pending)).length = 28 := by decide

theorem filed_limit :
    some 17 ∈ courtOptions (ctx policy) ∧ ¬BookSanctions.allowed (ctx policy) (some 17) := by
  rw [BookSanctions.filed _ checked (doc := doc 16) rfl (n := 16) rfl]
  decide

abbrev Line := Report Unit (fun _ => Option Nat)
def trial (xs : List (Option Nat)) (q : Paragraph) : List Line :=
  match q with
  | ⟨.security,⟨4,_⟩⟩ => xs.map fun v _ => some v
  | _ => [fun _ => none]

def compare (xs ys : List (Option Nat)) :=
  verify [()] (trial xs) (trial ys)

def intended := courtOptions (ctx pending)
def without16 := intended.filter fun x => decide (x ≠ some 16)

theorem omitted :
    compare intended without16 = false ∧ compare intended (none :: intended) = false ∧
    compare intended (some 16 :: intended) = true ∧
    (absent [()] (trial intended ⟨.security,4⟩) (trial without16 ⟨.security,4⟩)).map
      (fun f => f ()) = [some (some 16)] := by decide

theorem hidden :
    sameRow [()] (fun _ : Unit => (none : Option (Option Nat))) (fun _ => some none) = false ∧
    sameRow [()] (fun _ : Unit => some (none : Option Nat)) (fun _ => some (some 0)) = false := by
  decide

end Obligations.Audit.BookEnumerate
