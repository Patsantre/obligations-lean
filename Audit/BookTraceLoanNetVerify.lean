import Audit.BookTraceLoanNetSource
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


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Surety Linked

def slicePass (l : Loan String Party) (day : Nat) (m : Moment) (b : Tranche) :=
  match l.slice b day with
  | .error _ => false
  | .ok a =>
    let p := detailedPart l day m b
    decide (a.confirmed = Amounts.mk p.confirmed 0 ∧ a.unresolved = Amounts.mk p.undecided 0)

theorem slicePass_exact (l : Loan String Party) (day : Nat) (m : Moment) (b : Tranche) :
    slicePass l day m b = true ↔ ∃ a, l.slice b day = .ok a ∧ matchesPart l day m b a := by
  cases h : l.slice b day <;> simp [slicePass,h,matchesPart]

def audit (x : Replay.Record Party) (cap : Nat) :=
  let l := x.loan
  let d := x.date
  let take := fun n => decide ((assess l d x.demand ⟨n,0⟩).toOption = some (min cap n))
  match l.endEvent with
  | .debtorLiquidated m =>
    decide (m.day ≤ d) && (checkLoan l).toOption.isSome &&
    decide ((l.succession.atDay l.originalDebtor d).standing = Change.Standing.continues) &&
    l.tranches.all (slicePass l d m) &&
    take (lowerTotal l d m l.tranches) && take (upperTotal l d m l.tranches)
  | _ => false

theorem audit_exact (x : Replay.Record Party) (cap : Nat) :
    audit x cap = true ↔ ∃ m, conditions x m cap := by
  have validEq : (checkLoan x.loan).toOption.isSome = true ↔ checkLoan x.loan = .ok () := by
    cases checkLoan x.loan <;> simp [Except.toOption]
  have take (n : Nat) :
      (assess x.loan x.date x.demand ⟨n,0⟩).toOption = some (min cap n) ↔
        assessed x.loan x.date x.demand cap n := by
    unfold assessed
    cases assess x.loan x.date x.demand ⟨n,0⟩ <;> simp [Except.toOption]
  cases h : x.loan.endEvent <;>
    simp [audit,conditions,h,validEq,take,partsAgree,List.all_eq_true,slicePass_exact,and_assoc]

variable (f : Desk.Form Party Bank) (c : Contract) (r : Timing.Reading)

def test :=
  let p := Timing.project r c
  Timing.supported f c && (extract f p).toOption.isSome &&
    match Replay.capture p f,extractRequest f [] with
    | some x,some _ => audit x (ceiling x)
    | _,_ => false

theorem test_exact : test f c r = true ↔ supported f c r := by
  cases h : extract f (Timing.project r c) <;>
    cases e : Replay.capture (Timing.project r c) f <;> cases v : extractRequest f [] <;>
    simp [test,supported,h,e,v,audit_exact,Except.toOption]

end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
