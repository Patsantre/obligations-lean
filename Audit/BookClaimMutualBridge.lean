import Audit.BookClaimMutualSecurity
namespace Obligations.Audit.BookClaimMutualBridge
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
open BookClaimMutualReview
open Novation (Deed Security)
open BookClaimMutualNovation BookClaimMutualSecurity

def joint (v : View) (o : Result) :=
  BookClaimMutualTests.consistent v o ∧
  ∀ a : Deed String, ∀ r : Novation.Result String,
    a.apply o.2.book (day 20) (day 20) = .ok r → r.status = .replaced →
      survives a r ∧
      (a.consents = [] → ∀ s : Security String, s ∈ r.carried ↔
        s ∈ a.securities.eraseDups ∧ s.provider = a.debtor ∧ s.retainedByParties = true)

theorem extend (v : View) (o : Result) (p : possible v o) : joint v o := by
  obtain ⟨_,fresh,free⟩ := BookClaimRelease.allBooks v o p
  have init : original o.2.book := by
    refine ⟨?_,fresh⟩
    rw [free]
    intro q mem;cases mem
  refine ⟨BookClaimMutualTests.extend v o p,?_⟩
  intro a r run changed
  exact ⟨together a _ _ _ init r run changed,withoutConsent a _ _ _ r run changed⟩

theorem witness105 (i : Input) (a : Reading) :
    (∃ o, joint ⟨i,day 20,day 20,a⟩ o) ↔
    0 < i.k ∧ i.z ≤ i.k*29 ∧ BookClaimPolicyModel.ready i a := by
  rw [← BookClaimPolicyModel.domain]
  exact ⟨fun ⟨o,h⟩ => ⟨o,h.1.1.1⟩,fun ⟨o,p⟩ => ⟨o,extend _ o p⟩⟩

theorem unique (v : View) (x y : Result) (p : joint v x) (q : joint v y) : x = y :=
  BookClaimMutualTests.unique _ _ _ p.1 q.1

def replacement : Key := {reverseKey with duty := "new-loan"}
def provider := "bank-third"
def replace (k : Nat) (consent : Bool) : Deed String :=
  {id := "replacement",signed := day 14,debtor := reverseKey.debtor,creditor := reverseKey.creditor,
    originals := [⟨reverseKey,⟨.money "R",.sale⟩,.whole⟩],
    replacement := ⟨replacement,⟨.money "R",.loan⟩,k,true,day 18⟩,intent := .replace,
    debtorAssented := yes,creditorAssented := yes,form := yes,essentialTerms := yes,
    permittedByLawAndNature := yes,
    securities := [⟨"S",.surety,reverseKey,provider,true,.whole⟩],
    consents := if consent then [⟨"S",reverseKey,replacement,provider,day 13,yes⟩] else []}

def forgiveLoan (w : Nat) : Release String :=
  {piece "partial" true 0 w 19 with
    main := replacement,
    coverage := .named [⟨replacement,.part ⟨0,w⟩,none⟩]}

def exampleAt (k z w : Nat) (consent : Bool) : Calc (Nat × Nat × Nat × Nat) := do
  let r ← (replace k consent).apply (file k z .basis none none).book (day 20) (day 20)
  let out ← (forgiveLoan w).apply r.book (day 20) (day 20)
  return (r.carried.length,← out.book.remaining reverseKey (day 20) (day 20),
    ← out.book.remaining replacement (day 20) (day 20),
    ← out.book.remaining main (day 20) (day 20))

theorem exampleCase :
    exampleAt 3 87 1 false = .ok (0,0,2,3) ∧
    exampleAt 3 87 1 true = .ok (1,0,2,3) := by
  exact ⟨rfl,rfl⟩

end Obligations.Audit.BookClaimMutualBridge
