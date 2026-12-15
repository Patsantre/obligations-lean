import Audit.BookClaimMutualTimeline
namespace Obligations.Audit.BookClaimMutualTie
open BookClaimSetoff (Timing)
open BookOverdue (day)
open BookClaimBook
open BookClaimHistory (Ledger)
open BookClaimHistoryRows (ledger)
open AssignedSetoff (Reading)
open BookClaimPolicyModel (View possible)
open BookClaimBookModel (Input Result)
open BookClaimSetoffJoint (banned unresolved enabled)
open BookClaimConcurrentJoint (outcome)
open Forgiveness (Release Status fullPayment)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimReleaseTerms BookClaimReleaseRun
open Forgiveness (Document)
open Surety (Moment)
open BookClaimReplay
open BookClaimReplayOne BookClaimReplayQueue
open BookClaimReplayDates
open BookClaimReplayLoop (valid strip)
open BookClaimReplayArchive (initial retain noPacts)
open BookClaimMutual
open BookClaimMutualPair
open BookClaimMutualLoop
open BookClaimMutualSubmit
open BookClaimMutualTimeline

def piece (name : String) (rev : Bool) (lo hi date : Nat) : Release String :=
  let key := if rev then reverseKey else main
  {offer false true with
    id := name, main := key, formation := .signed (day date) yes,
    conditionalOnPayment := none, coverage := .named [⟨key,.part ⟨lo,hi⟩,none⟩]}

def first (name : String) : Doc := .single (piece name false 0 1 19)
def bothWays (name : String) (d : Nat) : Doc :=
  .mutual "both" (piece name false 1 2 d) (piece "right" true 0 1 d)

def initialBook := (file 1 0 .basis none none).book
def observe (x y : Doc) : Calc (Nat × Nat) := do
  let one ← submit x initialBook (day 20) (day 20)
  let two ← submit y one.book (day 20) (day 20)
  return (← two.book.remaining main (day 20) (day 20),
    ← two.book.remaining reverseKey (day 20) (day 20))

theorem distinct :
    observe (first "s") (bothWays "left" 19) = .ok (28,0) ∧
    observe (bothWays "left" 19) (first "s") = .ok (28,0) := by
  exact ⟨rfl,rfl⟩

theorem collision :
    observe (first "s") (bothWays "s" 19) = .ok (28,0) ∧
    observe (bothWays "s" 19) (first "s") = .ok (28,0) := by
  exact ⟨rfl,rfl⟩

theorem genuine :
    observe (first "both") (bothWays "left" 19) = .error (.conflictingEntry "both") ∧
    observe (bothWays "left" 19) (first "both") = .error (.conflictingEntry "both") := by
  exact ⟨rfl,rfl⟩

def overlapDoc : Doc := .single (piece "overlap" false 1 3 19)

theorem overlap :
    observe overlapDoc (bothWays "left" 19) = .error .chronology ∧
    observe (bothWays "left" 19) overlapDoc = .error .chronology := by
  exact ⟨rfl,rfl⟩

def move (restore : Bool) : Calc (Nat × Nat) := do
  let one ← submit (first "s") (initialBook.throughDate (day 18)) (day 18) (day 20)
  let b := if restore then refresh initialBook one.book (day 20) else one.book
  let two ← submit (bothWays "s" 19) b (day 20) (day 20)
  return (← two.book.remaining main (day 20) (day 20),
    ← two.book.remaining reverseKey (day 20) (day 20))

theorem shifted : move false = .error .incomplete ∧ move true = .ok (28,0) := by
  exact ⟨rfl,rfl⟩

def amount : Doc := .single {piece "amount" false 0 1 19 with
  coverage := .sum 1 { principal := main }}

theorem asymmetry :
    observe amount (bothWays "left" 19) = .ok (28,0) ∧
    observe (bothWays "left" 19) amount = .error .chronology := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookClaimMutualTie
