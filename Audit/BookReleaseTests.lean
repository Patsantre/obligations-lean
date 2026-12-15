import Audit.BookReleaseNotice
namespace Obligations.Audit.BookRelease
open IndependentGuarantee IndependentGuarantee.Termination
open Surety (Moment)
variable {K P : Type}

open BookCashBankTests (L fixedAmount)
def contract := L {fixedAmount with paid := 400}
def file (paid : Bool) (xs : List (Variation.Delivered String String)) :=
  let f := BookBank.file contract paid
  {f with original := {f.original with returnRequired := true},events := xs}
def waiver : Release.Statement String String :=
  ⟨"г","текст","фонд","банк",⟨14,1⟩,true,true⟩
def consent : Release.Statement String String :=
  ⟨"г","текст","банк","фонд",⟨14,3⟩,true,true⟩
def offer : Variation.Delivered String String := ⟨⟨14,2⟩,.ending (.waiver waiver {})⟩
def agreement : Variation.Delivered String String :=
  ⟨⟨14,4⟩,.ending (.agreement ⟨waiver,⟨14,2⟩,consent⟩ {})⟩
def back (item : Release.ReturnedItem) : Variation.Delivered String String :=
  ⟨⟨15,1⟩,.ending (.returned ⟨"г","банк","фонд",item,none⟩)⟩
def state (paid : Bool) (xs : List (Variation.Delivered String String)) (day : Nat) :=
  (inspect (file paid xs) ⟨day,2⟩).map fun r =>
    (r.newDemands,r.first.map Fact.ground,r.documentBack,r.pending.length)

theorem return_test :
    state false [offer] 16 = .ok (.accepting,[],false,1) ∧
    state false [offer,back .copyOnly] 16 = .ok (.accepting,[],false,1) ∧
    state false [offer,back .issuedInstrument] 16 = .ok (.closed,[.statutory .waiver],true,0) ∧
    state false [agreement,back .acceptedEquivalent] 16 = .ok (.closed,[.statutory .agreement],true,0) ∧
    state true [] 16 = .ok (.closed,[.statutory .paid],false,0) ∧
    state false [] 21 = .ok (.closed,[.statutory .expired],false,0) := by
  repeat' first | apply And.intro | rfl

theorem earlier_demand :
    ((position (file false []) "т" ⟨21,2⟩).map Position.outstanding) =
      .ok (some (BookBank.bankRight contract)) := by rfl

def uncertain : Fact := ⟨.other,⟨21,none⟩⟩
def ended : Fact := ⟨.statutory .expired,⟨21,some 0⟩⟩

theorem tied :
    firstEvents [uncertain,ended] = [uncertain,ended] ∧
    fixed [uncertain,ended] ended = true ∧ fixed [uncertain,ended] uncertain = false := by decide

end Obligations.Audit.BookRelease
