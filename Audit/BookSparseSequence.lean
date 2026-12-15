import Audit.BookSparseMissing
namespace Obligations.Audit.BookFill.Sparse
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings
open Identity Versions ParagraphFields
set_option maxHeartbeats 800000
variable {I K : Type} {V : K → Type}

namespace Payments
open BookChronology SuretyConsistency Intake.OriginTrace Intake.OriginTrace.Capital
open Surety (PaymentSplit)
variable {T : Type}

namespace Long
variable (n : Nat)
variable (ix : I → Nat)
local notation "E" => part n ∘ ix

open BookChronology.Tests
def fileAt (i : Nat) : Raw Nat String Nat :=
  let lo := if last n ≤ i then 8 else 0
  let width := if i = 0 ∨ last n ≤ i then 2 else 10
  let m := Surety.Moment.mk 12 ((i+1)/2)
  ⟨p,m,13,[suit ⟨10,0⟩ lo,suit m width],
    (fun k => match k with | .surviving => i/2 | _ => 0)⟩

theorem mark (t : Nat) (a b : Nat) :
    summaryOf out ⟨12,t⟩ 13 [suit ⟨10,0⟩ a,suit ⟨12,t⟩ b] =
    summaryOf out cut 13 [suit ⟨10,0⟩ a,suit cut b] := by
  simp only [summaryOf,scan,List.forIn_cons,List.forIn_nil,BookChronology.step,suit,cut,
    Surety.Moment.before,Nat.lt_irrefl,show decide (t < t) = false by simp,bind,Except.bind]
  rfl

theorem real (i : Nat) : parse (fileAt n i) = some (part n i) := by
  apply (parse_exact ..).mpr
  obtain ⟨run,before,after,balance⟩ := raw
  refine ⟨out,100,40,20,run,before,after,by decide,?_,?_,balance,?_,rfl⟩
  · change 9 ≤ 12; decide
  · change 12 ≤ 13; decide
  simp only [fileAt,part,mark]
  split <;> first | rfl | split <;> rfl
end Long
end Payments
end Obligations.Audit.BookFill.Sparse
