import Audit.BookSparseDocuments
import Audit.BookChronologyTests
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Chain
open Node
open BookChronology.Tests

def document (tag lo width : Nat) : Raw Nat String Nat :=
  ⟨p,cut,13,[suit ⟨10,0⟩ lo,suit cut width],
    (fun k => match k with | .surviving => tag | _ => 0)⟩

def archive (lower : Nat) : Node → Raw Nat String Nat
  | a => document 1 0 2
  | b => document 1 0 10
  | c => document 2 0 10
  | d => document 2 lower (10 - lower)

theorem real (m : Node) : parse (archive 8 m) = some (sequence 8 m) := by
  apply (parse_exact ..).mpr
  obtain ⟨run,before,after,balance⟩ := raw
  cases m <;> exact ⟨out,100,40,20,run,before,after,by decide,by decide,by decide,balance,rfl,rfl⟩

theorem real_two (m : Node) : parse (archive 2 m) = some (sequence 2 m) := by
  apply (parse_exact ..).mpr
  obtain ⟨run,before,after,balance⟩ := raw
  cases m <;> exact ⟨out,100,40,20,run,before,after,by decide,by decide,by decide,balance,rfl,rfl⟩

theorem project (n : Nat) (ok : ∀ i, parse (archive n i) = some (sequence n i)) :
    verify (archive n) nodes cover = some (check (sequence n) nodes) := by
  have yes : present (archive n) nodes = true :=
    List.all_eq_true.mpr (fun i _ => by rw [ok i]; rfl)
  have same : recovered (archive n) nodes cover yes = sequence n := by
    funext i
    exact Option.some.inj (((parse_exact ..).mpr
      (read_exact (archive n) nodes cover yes i)).symm.trans (ok i))
  rw [verify,dif_pos yes,same]

theorem bad : verify (archive 8) nodes cover = some false := (project 8 real).trans rfl
theorem good : verify (archive 2) nodes cover = some true := (project 2 real_two).trans rfl

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

theorem proper (n : Node) : together105 (archive 8 ∘ omit n) P B k :=
  ⟨sequence 8 ∘ omit n,fun i => (parse_exact ..).mp (real (omit n i)),triples P B k n⟩

theorem fails : ¬together105 (archive 8) P B k := by
  rw [← verify_exact _ nodes cover]
  rw [bad]
  simp

theorem succeeds : together105 (archive 2) P B k :=
  (verify_exact _ nodes cover ..).mp good

end Chain
end Payments
end Obligations.Audit.BookFill.Sparse
