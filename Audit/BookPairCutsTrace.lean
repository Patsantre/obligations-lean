import Audit.BookPairCutsFile
namespace Obligations.Audit.BookPairCuts
open IndependentGuarantee IndependentGuarantee.Variation IndependentGuarantee.Cession
open BookRevokeCuts BookAutonomyCuts
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option quotPrecheck false

abbrev Answer := Except Error (Option (Obligation Nat (Transfer Nat)))
abbrev Row := Answer × Answer × Answer
abbrev Sheet := Row × Row

def row (f : File Nat Nat) (who : Nat) : Row :=
  (collect f who 1,collect f who 3,collect f who 4)

def observe (f : File Nat Nat) : Sheet := (row f 0,row f 3)

inductive Status where | priorReview | retained | transferred deriving DecidableEq

def blocked : Answer := .error (.assignment .accruedRight)

def outcomes : Status → Sheet
  | .priorReview => ((blocked,blocked,blocked),(blocked,blocked,blocked))
  | .retained => ((paymentTo 0,paymentTo 0,paymentTo 0),(.ok none,.ok none,.ok none))
  | .transferred => ((paymentTo 3,.error .collision,.ok none),(.ok none,.error .collision,paymentTo 3))

def state (revoked paired signed : Bool) (kind : AssignmentClause) :=
  if revoked then Status.priorReview else
    if pass paired signed kind then .transferred else .retained

theorem answer (revoked paired signed : Bool) (kind : AssignmentClause) :
    observe (dossier revoked paired signed kind) = outcomes (state revoked paired signed kind) := by
  cases revoked <;> cases paired <;> cases signed <;> cases kind <;> rfl

end Obligations.Audit.BookPairCuts
