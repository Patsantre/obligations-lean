import Audit.BookEnumerateTests
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

def Method (p : Paragraph) :=
  ∀ args : (entry p).schema.Parameters, ∀ a,
    {x : Option (instanceAt p args).Outcome //
     ∀ y, Witness (instanceAt p args).model a y → some y = x}

theorem pair {A B : Type} {x : A × B} {a : A} {b : B}
    (h : x.1 = a) (g : x.2 = b) : x = (a,b) := Prod.ext h g

theorem readOk {A E : Type} {x : A} {z : Except E A}
    (h : z = .ok x) : some x = z.toOption := by rw [h]; rfl

theorem readOpt {A E : Type} {x : A} {z : Except E (Option A)}
    (h : z = .ok (some x)) : some x = z.toOption.join := by rw [h]; rfl

theorem pairOk {A B E : Type} {x : A × B} {a : A} {z : Except E B}
    (h : x.1 = a) (g : z = .ok x.2) : some x = z.toOption.map (fun b => (a,b)) := by
  rw [g,← h]
  rfl

theorem balance {n a b c : Nat} (e : n + a + b = c) : n = c - b - a := by omega

end Obligations.Audit.BookDerive
