import Audit.BookRevokeCutsComplete
import Audit.BookPairTests
namespace Obligations.Audit.BookPairCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Cession
open BookRevokeCuts BookAutonomyCuts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

def stepTime : Surety.Moment := ⟨14,3⟩
def main (paired : Bool) : MainHistory Nat Nat :=
  {moves := if paired then [⟨1,1,0,3,stepTime⟩] else [],completeThrough := some stepTime}
def proposal (signed : Bool) : Deal Nat Nat :=
  {id := 40,instrument := 100,fromParty := 0,toParty := 3,conditionalOnPermission := true,
   consent := if signed then some ⟨100,40,2,0,3,⟨14,1⟩⟩ else none}
def dossier (revoke paired signed : Bool) (kind : AssignmentClause) : File Nat Nat :=
  let f := recordOf revoke .paper true 8
  {f with original := {f.original with assignment := kind},mainHistory := main paired, events := f.events.take 2 ++ [⟨stepTime,.assignment (proposal signed)⟩] ++ f.events.drop 2}

def collect (f : File Nat Nat) (who order : Nat) :=
  f.claim ⟨{request price 20 with fromParty := who},order⟩ ⟨15,3⟩

def display : Except Error (Option (Obligation Nat (Transfer Nat))) → Nat
  | .ok none => 0
  | .ok (some ⟨2,b,.perform ⟨.money 7,v⟩⟩) => 100*b+v
  | .error .collision => 999
  | .error (.assignment .accruedRight) => 998
  | _ => 997

def pass (paired signed : Bool) (kind : AssignmentClause) :=
  paired && match kind with
  | .prohibited => false
  | .withConsent => signed
  | .withoutConsent => true

def instrument (kind : AssignmentClause) : Terms Nat Nat := {price with assignment := kind}

def proofOfMove (paired signed : Bool) (kind : AssignmentClause) :=
  BookPair.report (instrument kind) kind stepTime (main paired) 0 [proposal signed] =
    .ok .confirmed

def evidence (paired signed : Bool) (kind : AssignmentClause) :=
  ∃ title, (main paired).atTime (instrument kind) stepTime = .ok title ∧
    BookPair.linked (instrument kind) kind stepTime 0 [proposal signed] ∧
    BookPair.Ordered (BookPair.requests [proposal signed] stepTime) (BookPair.recorded title)

def confirmed : Except Cession.Issue (BookPair.Result Nat) → Bool
  | .ok .confirmed => true
  | _ => false

theorem reflects (r : Except Cession.Issue (BookPair.Result Nat)) :
    r = .ok .confirmed ↔ confirmed r = true := by
  cases r with
  | error _ => simp [confirmed]
  | ok k => cases k <;> simp [confirmed]

theorem moveExact (paired signed : Bool) (kind : AssignmentClause) :
    evidence paired signed kind ↔ pass paired signed kind = true := by
  rw [evidence,← BookPair.complete,reflects]
  cases paired <;> cases signed <;> cases kind <;> rfl

def paymentTo (b : Nat) : Except Error (Option (Obligation Nat (Transfer Nat))) :=
  .ok (some ⟨2,b,.perform ⟨.money 7,17⟩⟩)

end Obligations.Audit.BookPairCuts
