import Audit.BookClaimMutualOrder
namespace Obligations.Audit.BookClaimMutualReview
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
open BookClaimMutualOrder
open BookFill.Sales.Timed.OrderAudit.Timeline.Portfolio (Reorder)
open BookClaimMutualTie

abbrev Query := Discharge.Target String String × Discharge.Extent

inductive Answer where
  | failed (issue : Damages.Issue String)
  | balances (values : List Nat)
  deriving DecidableEq

def sequence (cut known : Moment) : Ledger → List Doc → Calc Ledger
  | b,[] => .ok b
  | b,d :: ds => do
    let r ← submit d b cut known
    sequence cut known r.book ds

def report (b : Ledger) (cut known : Moment) (qs : List Query) (ds : List Doc) : Answer :=
  let compute : Calc (List Nat) := do
    let last ← sequence cut known b ds
    qs.mapM fun q => last.remaining q.1 cut known q.2
  match compute with
  | .ok ns => .balances ns
  | .error e => .failed e

def check (b : Ledger) (cut known : Moment) (qs : List Query) :=
  review (report b cut known qs)

theorem complete (b : Ledger) (cut known : Moment) (qs : List Query) (ds : List Doc) (ans : Answer) :
    check b cut known qs ds = some ans ↔
      ∀ ys, Reorder ds ys → report b cut known qs ys = ans :=
  exactAnswer _ _ _

theorem stable (b : Ledger) (cut known : Moment) (qs : List Query) (ds ys : List Doc)
    (h : Reorder ds ys) : check b cut known qs ds = check b cut known qs ys :=
  invariant _ h

def two : List Query := [(main,.whole),(reverseKey,.whole)]
def read := report initialBook (day 20) (day 20) two
def tested := check initialBook (day 20) (day 20) two

theorem swap (x y : Doc) : Reorder [x,y] [y,x] :=
  .cons (BookClaimMutualOrder.self [y]) (.next y (.here []))

theorem openQuestion :
    tested [amount,bothWays "left" 19] = none ∧
    tested [bothWays "left" 19,amount] = none := by
  have diff : read [amount,bothWays "left" 19] ≠ read [bothWays "left" 19,amount] := by
    change Answer.balances [28,0] ≠ Answer.failed .chronology
    intro h; contradiction
  exact ⟨splitDecision read (swap ..) diff,splitDecision read (swap ..) (Ne.symm diff)⟩

theorem agreed :
    tested [first "s",bothWays "s" 19] = some (.balances [28,0]) ∧
    tested [overlapDoc,bothWays "left" 19] = some (.failed .chronology) ∧
    tested [first "both",bothWays "left" 19] = some (.failed (.conflictingEntry "both")) := by
  exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookClaimMutualReview
