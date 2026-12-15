import Audit.BookSparseCheck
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
inductive Node where | a | b | c | d deriving DecidableEq, Repr
open Node
def nodes := [a,b,c,d]
theorem cover (i : Node) : i ∈ nodes := by cases i <;> simp [nodes]

def item (tag l width : Nat) : Episode Nat :=
  ⟨⟨⟨⟨20,100,40⟩,⟨9,0⟩,⟨9,0⟩,()⟩,⟨⟨20,l,l,width⟩,⟨12,1⟩,⟨13,1⟩,()⟩,some 20⟩,
    (fun k => match k with | .surviving => tag | _ => 0),by change 40 ≤ 100; decide,Nat.le_refl _⟩

def sequence (lower : Nat) : Node → Episode Nat
  | a => item 1 0 2
  | b => item 1 0 10
  | c => item 2 0 10
  | d => item 2 lower (10 - lower)

def omit : Node → Option Bool → Node
  | a => fun x => match x with | none => b | some false => c | some true => d
  | b => fun x => match x with | none => a | some false => c | some true => d
  | c => fun x => match x with | none => a | some false => b | some true => d
  | d => fun x => match x with | none => a | some false => b | some true => c

def three := [none,some false,some true]
theorem enumerated (i : Option Bool) : i ∈ three := by
  rcases i with _|(_|_) <;> simp [three]

variable (P B : Type) [DecidableEq P] [DecidableEq B] (k : Intake.Desk.Register)

theorem triples (n : Node) : compatible (sequence 8 ∘ omit n) P B k := by
  apply (check105 _ three enumerated P B k).mp
  cases n <;> rfl

theorem impossible : ¬compatible (sequence 8) P B k := by
  rw [← check105 _ nodes cover]
  exact Bool.false_ne_true

theorem boundary : compatible (sequence 2) P B k := by
  apply (check105 _ nodes cover P B k).mp
  rfl

theorem direct_only (i j : Node) (h : edge (sequence 8) i j) :
    low (sequence 8) i ≤ high (sequence 8) j := by
  have t := (link_exact ..).mpr h
  cases i <;> cases j <;> first | exact (by decide) | exact (Bool.false_ne_true t).elim
end Chain
end Payments
end Obligations.Audit.BookFill.Sparse
