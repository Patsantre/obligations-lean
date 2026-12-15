import Audit.BookReplayAnswers
namespace Obligations.Audit.BookFill.Identity
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
variable {Id Party I : Type} [DecidableEq Id] [DecidableEq Party] {r : Profile}
variable (d : Case Id Party r)
local notation "D" => rest d.terms d.rows
local notation "R" => refsAt (location d.p d.cut d.day D)
local notation "W" => whole d.p d.out d.a d.b d.other d.cut d.day d.amount D
local notation "F" => BookColumns.book R W
local notation "A" => fun xs => assess (stamp d.cut d.day xs) r
set_option maxHeartbeats 1500000
local notation "U" => index R (paragraph Tag.suit,())
local notation "M" => registry R (BookColumns.plan R W) (domain (histories d.cut d.day) r)
local notation "L" => fun xs => lo d.amount (summaryOf d.out d.cut d.day xs)
open IndependentGuarantee.BeneficiaryLiability (Shares)

inductive Topic where | penalty | distribution | liability
  deriving DecidableEq

def topic : Topic → Paragraph
  | .penalty => relief
  | .distribution => bank20
  | .liability => bank22

def AnswerType : Topic → Type
  | .penalty => Option Nat
  | .distribution => Shares
  | .liability => Nat × Nat

theorem distinct_suit (k : Topic) : topic k ≠ paragraph .suit := by
  cases k <;> intro e <;> cases e

theorem split_rows (q : Paragraph) :
    LocalVariants.fixed (leader q) = true ∨ q = paragraph .suit ∨ ∃ k, q = topic k := by
  have all : ParagraphReview.paragraphs.all (fun j =>
      LocalVariants.fixed (leader j) || !LocalVariants.fixed j) = true := rfl
  have yes := List.all_eq_true.mp all q (ParagraphReview.covers q)
  by_cases hit : LocalVariants.fixed (leader q) = true
  · exact .inl hit
  have bad : LocalVariants.fixed q = false := by simp [hit] at yes; exact yes
  have mem := (coverage.2 q).mp bad
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .inr (.inr ⟨.penalty,rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨.distribution,rfl⟩)
  exact .inr (.inr ⟨.liability,rfl⟩)

def triple (y : (planOf d).Result) : (k : Topic) → Option (AnswerType k)
  | .penalty => y.2 (relief,())
  | .distribution => y.2 (bank20,())
  | .liability => y.2 (bank22,())

private theorem inner_eq {α : Type _} {β : α → Type _} {i j : α} {x : β i} {y : β j}
    (h : (⟨i,x⟩ : Sigma β) = ⟨j,y⟩) : HEq x y := by
  cases h
  rfl

theorem triple_eq (e : Case Id Party r) (y : (planOf d).Result) (z : (planOf e).Result) (k : Topic) :
    reply d y (topic k) = reply e z (topic k) ↔ triple d y k = triple e z k := by
  constructor
  · intro h
    dsimp only [reply] at h
    have he := inner_eq h
    have same := eq_of_heq he
    have result := inner_eq same
    cases k <;> exact eq_of_heq result
  intro eq
  cases k
  · exact congrArg (fun x => (⟨relief,PUnit.unit,x⟩ : Reply)) eq
  · exact congrArg (fun x => (⟨bank20,PUnit.unit,x⟩ : Reply)) eq
  exact congrArg (fun x => (⟨bank22,PUnit.unit,x⟩ : Reply)) eq

end Obligations.Audit.BookFill.Identity
