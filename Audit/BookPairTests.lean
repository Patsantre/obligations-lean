import Audit.BookPairReport
namespace Obligations.Audit.BookPair
open IndependentGuarantee IndependentGuarantee.Cession
open Surety (Moment)
variable {K P A : Type}

open SystematicSecurity (transferAt exampleFile firstDecision)
theorem regression :
    firstDecision (exampleFile transferAt true) = .ok ("Б",some (.assignment .transferred)) ∧
    firstDecision (exampleFile ⟨6,4⟩ false) = .ok ("Б",some (.assignment .transferred)) ∧
    firstDecision (exampleFile transferAt false) = .error (.assignment .inconsistentMainHistory) :=
  ⟨rfl,rfl,rfl⟩

def g := {BookPromise.promise with assignment := AssignmentClause.withoutConsent}
def move (a b : String) : Move String String := ⟨g.secured,g.principal,a,b,⟨14,2⟩⟩
def deal (id a b : String) : Deal String String :=
  {id := id, instrument := g.id, fromParty := a, toParty := b}

def history (xs : List (Move String String)) : MainHistory String String :=
  {moves := xs,completeThrough := some ⟨14,2⟩,immediate := xs.zip (xs.drop 1)}

def loop := history [move "фонд" "Б",move "Б" "фонд"]
def ab := deal "1" "фонд" "Б"
def ba := deal "2" "Б" "фонд"
def again := deal "3" "фонд" "Б"

theorem reuse :
    passed g .withoutConsent ⟨14,2⟩ loop "фонд" [ab,ba,again] = true ∧
    report g .withoutConsent ⟨14,2⟩ loop "фонд" [ab,ba] = .ok .confirmed ∧
    report g .withoutConsent ⟨14,2⟩ loop "фонд" [ab,ba,again] = .ok .noOrderedPairing ∧
    report g .withoutConsent ⟨14,2⟩
      (history [move "фонд" "Б",move "Б" "фонд",move "фонд" "Б"])
      "фонд" [ab,ba,again] = .ok .confirmed := by
  repeat' first | apply And.intro | rfl

theorem gaps :
    report g .withConsent ⟨14,2⟩ loop "фонд" [ab] = .error .contestedEffect ∧
    report g .withConsent ⟨14,2⟩ loop "фонд" [{ab with conditionalOnPermission := true}] =
      .ok (.refused "1" .needsConsent) ∧
    report g .withoutConsent ⟨14,2⟩ {loop with immediate := []} "фонд" [ab] =
      .error .inconsistentMainHistory := by
  repeat' first | apply And.intro | rfl

end Obligations.Audit.BookPair
