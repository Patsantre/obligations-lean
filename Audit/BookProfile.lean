import Audit.BookReadings

namespace Obligations.Audit.BookReadings
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity
variable {I C E H K : Type} {V : K → Type}

structure Profile where
  notice54 : Bool := false
  wire54 : Bool := false
  exchange54 : Bool := false
  legalIncome : Bool := false
  keepMinimum : Bool := false
  agreedPriority : Bool := false
  deferred : Bool := false
  deriving DecidableEq

def sarbash : Profile := {}
def plenum54 : Profile := {notice54 := true,wire54 := true,exchange54 := true}

structure Terms where
  share : Option Nat
  clause : IndependentGuarantee.AssignmentClause

def choose (r : Profile) (t : Terms) : (x : Axis) → Kind x
  | .plain => ()
  | .notice => if r.notice54 then UnilateralConsistency.Reading.plenum54 else UnilateralConsistency.Reading.sarbash
  | .wire => if r.wire54 then WireConsistency.Reading.plenum54 else WireConsistency.Reading.sarbash
  | .exchange => if r.exchange54 then CurrencyConsistency.Reading.plenum54 else CurrencyConsistency.Reading.sarbash
  | .deposit => if r.legalIncome then Deposit.IncomeReading.legalRule else Deposit.IncomeReading.sarbashProposal
  | .minimum => if r.keepMinimum then Penalty.MinimumUnitReading.keepMinimum else Penalty.MinimumUnitReading.bookGap
  | .priority => match r.agreedPriority,t.share with
    | true,some n => Surety.Priority.agreed n
    | _,_ => Surety.Priority.originalFirst
  | .clause => t.clause
  | .accord => if r.deferred then AccordDischargeConsistency.Reading.deferred else AccordDischargeConsistency.Reading.sarbash

def select (p : Paragraph) (args : (entry p).schema.Parameters) (r : Profile) (t : Terms) :
    (instanceAt p args).Reading := cast (typed p args).symm (choose r t (axis p))

theorem restored (p : Paragraph) (args : (entry p).schema.Parameters) (r : Profile) (t : Terms) :
    cast (typed p args) (select p args r t) = choose r t (axis p) := by
  simp [select]

theorem same_axis (p : Paragraph) : axis (leader p) = axis p := by
  have all : ParagraphReview.paragraphs.all (fun q => decide (axis (leader q) = axis q)) = true := rfl
  exact of_decide_eq_true (List.all_eq_true.mp all p (ParagraphReview.covers p))

def plain := ParagraphReview.paragraphs.filter fun p => axis p == .plain

theorem counts : ParagraphReview.paragraphs.length = 105 ∧ plain.length = 96 := ⟨rfl,rfl⟩

theorem single (p : Paragraph) (args : (entry p).schema.Parameters)
    (h : axis p = .plain) (x y : (instanceAt p args).Reading) : x = y := by
  have one : ∀ a b : Kind (axis p), a = b := by rw [h]; intro a b; cases a; cases b; rfl
  have eq := one (cast (typed p args) x) (cast (typed p args) y)
  simpa using congrArg (cast (typed p args).symm) eq

theorem constant (r : Profile) (t u : Terms) (x : Axis)
    (clause : x ≠ .clause) (priority : x ≠ .priority) :
    choose r t x = choose r u x := by cases x <;> first | rfl | contradiction

end Obligations.Audit.BookReadings
