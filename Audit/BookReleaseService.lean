import Audit.BookReleaseTests
namespace Obligations.Audit.BookRelease
open IndependentGuarantee IndependentGuarantee.Termination
open Surety (Moment)
variable {K P : Type}

def knowledge : Knowledge String String := ⟨"г","банк",some .expired,⟨21,1⟩,none⟩
def message (who : String) (state : Bool) : Notice String String :=
  ⟨"г","банк",who,⟨21,1⟩,some ⟨21,2⟩,state,none⟩

def response (facts : List (Knowledge String String)) (ns : List (Notice String String)) :=
  (inspect (file false []) ⟨21,3⟩).bind fun r => r.notice facts ns (some ⟨21,2⟩)

def duty : Obligation String (Information String) :=
  ⟨"банк","наследник",.perform (.termination "г")⟩

theorem knowledge_test :
    response [] [] = .ok .knowledgeUnproved ∧
    response [knowledge] [message "фонд" true] = .ok (.due duty ⟨21,1⟩ none .late) ∧
    response [knowledge] [message "наследник" false] = .ok (.due duty ⟨21,1⟩ none .late) ∧
    response [knowledge] [message "наследник" true] =
      .ok (.due duty ⟨21,1⟩ (some ⟨21,2⟩) .timely) := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookRelease
