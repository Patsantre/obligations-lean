import Audit.BookBoundaryCommon
namespace Obligations.Audit.BookBoundary
open ClaimTransfer
variable {K P : Type}
open Defences
open Surety (Moment)

def report (day hour : Nat) (version : Edition) :=
  let c := BookLetters.chain true true
  let f := {c.base with terms := {c.base.terms with edition := version}}
  let g : Defences.Ground String String :=
    ⟨"G",f.claim.id,f.claim.debtor,.original,f.claim.creditor,⟨day,hour⟩,some ⟨11,0⟩,true⟩
  assess {c with base := f} g "C" ⟨12,0⟩

set_option maxRecDepth 8192
theorem delayed : report 8 0 .book2016 = .ok .preserved ∧
    report 8 1 .book2016 = .ok .laterGround := by constructor <;> rfl
theorem later : report 8 0 .sinceJune2018 = .error .reasonableTime := by rfl

def solve (a b k x y : Nat) :=
  let yes := [Moment.mk a 0]
  let no := [Moment.mk b 0]
  check yes no ([⟨k,0⟩] ++ [⟨x,0⟩,⟨y,0⟩].filter (safe yes))

theorem separate :
    check [⟨6,0⟩] [] [⟨9,0⟩] = true ∧
    check [] [⟨7,0⟩] [⟨9,0⟩,⟨5,0⟩] = true ∧
    solve 6 7 9 5 8 = false := by
  repeat' first | rfl | apply And.intro

end Obligations.Audit.BookBoundary
