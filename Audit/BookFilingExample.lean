import Audit.BookDispatchTests
namespace Obligations.Audit.BookFiling
open IndependentGuarantee IndependentGuarantee.Presentation
open Surety (Moment)
variable {K P : Type}

def base := BookBank.raw (BookCashBankTests.L BookCashBankTests.over)
def extra : Packet String String :=
  {base.main with annexes := [⟨"пояснение",.copy,some true,[base.ground]⟩], sent := ⟨13,2⟩,delivery := .received ⟨14,1⟩}
def filing := {base with bodyStates := [], additions := [extra]}
def policy (s : Supplements) : Policy String :=
  {supplements := s,required := [{kind := "акт"}]}
def cut := Commencement.When.endOfDay 14

theorem different_reasons :
    filing.inspect (policy .together) cut = .ok (.defective .ground) ∧
    filing.inspect (policy .linked) cut = .ok (.defective (.missing "акт")) ∧
    filing.knownDefects (policy .unresolved) cut = [.missing "акт"] := by
  exact ⟨rfl,rfl,rfl⟩

theorem corrected : filing.inspect (policy .unresolved) cut = .ok (.defective (.missing "акт")) := rfl

end Obligations.Audit.BookFiling
