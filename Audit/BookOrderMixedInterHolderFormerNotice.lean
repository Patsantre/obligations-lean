import Audit.BookOrderMixedInterHolderFormer
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I J : Type} [DecidableEq P]
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Proceedings
open Setoff SetoffOrderAgreement

namespace Interleave
open BatchTimeline (Ledger Notices write)
open BatchPayments (Answer)
namespace TimedReplay
namespace Titles
open Obligations.Audit.FiniteConsistency.History.Posting.IdentityCheck
open Succession
namespace Former
variable (e start : Event)
def reported (x : Nat × Letter P) (r : Relation) :=
  if (delivered x).any (fun a => r (a,start)) then
    (present e r x).map (fun n => {n with reportsCompletedTransfer := false})
  else present e r x

def reportAt (x : Nat × Letter P) (k : Option (Letter P) → Constraint) :=
  match delivered x with
  | none => letterAt e x k
  | some a => earlier a start
      (letterAt e x fun o => k (o.map fun (n : Letter P) => {n with reportsCompletedTransfer := false}))
      (letterAt e x k)

theorem report_exact {r : Relation} (hr : chronological r) (x : Nat × Letter P)
    (k : Option (Letter P) → Constraint) :
    (reportAt e start x k).run r = (k (reported e start x r)).run r := by
  cases h : delivered x with
  | none => simp [reportAt,h,letter_exact e hr,reported,Option.any]
  | some a => cases ha : r (a,start) <;> simp [reportAt,h,earlier_exact hr,ha,letter_exact e hr,reported,Option.any]

def collect : List (Nat × Letter P) → (List (Letter P) → Constraint) → Constraint
  | [],k => k []
  | x :: xs,k => reportAt e start x fun o => collect xs fun ns =>
    match o with
    | none => k ns
    | some n => k (n :: ns)

theorem collect_exact {r : Relation} (hr : chronological r) (xs : List (Nat × Letter P))
    (k : List (Letter P) → Constraint) :
    (collect e start xs k).run r = (k (xs.filterMap (fun x => reported e start x r))).run r := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [collect,report_exact e start hr,ih,List.filterMap]
    cases reported e start x r <;> rfl

variable (s : Sale P) (p : Ticket P)
def noticeDecision (ns : List (Letter P)) (ds : List (Proof P)) : Except ClaimTransfer.Issue Bool := do
  let reports ← ClaimTransfer.noticeResults ns s.proposal p.payment.stamp ds
  ClaimTransfer.consistentNotice (reports.map fun n => n.state = .absent || n.state = .oldAgain)

def lettersAt (r : Relation) := s.letters.filterMap (fun x => reported (point p) (transfer s) x r)
def proofsAt (r : Relation) := (prefixOf r proofKey (point p) s.proofs).map Prod.snd
def result (r : Relation) :=
  if r (transfer s,point p) then (noticeDecision s p (lettersAt s p r) (proofsAt s p r)).toOption
  else some true

def classify (k : Bool → Constraint) :=
  earlier (transfer s) (point p)
    (collect (point p) (transfer s) s.letters fun ns => priorList proofKey (point p) s.proofs fun ds =>
      match noticeDecision s p ns (ds.map Prod.snd) with
      | .error _ => constant false
      | .ok ok => k ok)
    (k true)

theorem classify_exact {r : Relation} (hr : chronological r) (k : Bool → Constraint) :
    (classify s p k).run r = true ↔ ∃ v, result s p r = some v ∧ (k v).run r = true := by
  simp only [classify,earlier_exact hr,collect_exact _ _ hr,priorList_exact hr,result,lettersAt,proofsAt]
  split
  · cases noticeDecision s p (s.letters.filterMap (fun x => reported (point p) (transfer s) x r))
      ((prefixOf r proofKey (point p) s.proofs).map Prod.snd) <;> simp [Except.toOption,constant]
  simp

def instrument (r : Relation) : ClaimTransfer.File String P Unit where
  claim := Path.claim s.character s.proposal s.part
  opening := s.proposal.move.effective
  completeThrough := p.payment.stamp
  proposal := s.proposal
  terms := s.terms
  notices := lettersAt s p r
  proofs := proofsAt s p r
  opensBeforeEntries := true

def receipt (id : String) : ClaimTransfer.Entry String (ClaimTransfer.Posting String P Unit) :=
  ⟨s.proposal.move.right,id,p.payment.stamp,
    .payAllocated ⟨s.proposal.move.debtor,s.proposal.move.fromParty,(),p.payment.payment.cash,false⟩ 0⟩

open ClaimTransfer in
theorem postPassed {Key Party Item : Type} [DecidableEq Key] [DecidableEq Party] [DecidableEq Item]
    (f : File Key Party Item) (s : Account Key Party f.claim.quantity) (id : Key) (t : Moment)
    (cash : Nat) (positive : cash ≠ 0) (passed : s.finding.passes = true)
    (different : f.claim.creditor ≠ s.holder) (parties : f.claim.debtor ≠ f.claim.creditor)
    (ordinary : s.canStillPayOld = false) :
    let row : Entry Key (Posting Key Party Item) := ⟨f.claim.id,id,t,
      .payAllocated ⟨f.claim.debtor,f.claim.creditor,f.claim.item,cash,false⟩ 0⟩
    f.post s row = (do
      let reports ← noticeResults f.notices f.proposal t f.proofs
      let protectedOld ← consistentNotice (reports.map fun n => n.state = .absent || n.state = .oldAgain)
      if protectedOld then
        return (s.credit cash).storeOld id {credited := min s.holderBalance cash}
      else return s.storeOld id {misdirected := cash,possibleAssigned := min s.holderBalance cash}) := by
  have zero : s.credit 0 true = s := by cases s; simp [Account.credit]
  simp [File.post,Posting.selfPayment,File.pay,File.payHolder,positive,passed,
    different,parties,ordinary,zero,Option.any,Nat.not_lt_zero,bind,Except.bind,pure,Except.pure]
  repeat' split <;> simp_all


theorem post_exact {r : Relation} (after : r (transfer s,point p) = true)
    (id : String) (a : ClaimTransfer.Account String P (instrument s p r).claim.quantity)
    (pos : p.payment.payment.cash ≠ 0) (passed : a.finding.passes = true)
    (diff : s.proposal.move.fromParty ≠ a.holder)
    (parties : s.proposal.move.debtor ≠ s.proposal.move.fromParty) (ordinary : a.canStillPayOld = false) :
    ((instrument s p r).post a (receipt s p id)).toOption =
      (result s p r).map (fun ok => if ok then
        (a.credit p.payment.payment.cash).storeOld id {credited := min a.holderBalance p.payment.payment.cash}
      else a.storeOld id {misdirected := p.payment.payment.cash,possibleAssigned := min a.holderBalance p.payment.payment.cash}) := by
  have eq := postPassed (instrument s p r) a id p.payment.stamp
    p.payment.payment.cash pos passed diff parties ordinary
  refine (congrArg Except.toOption eq).trans ?_
  rw [result,if_pos after]
  unfold noticeDecision
  simp only [instrument,bind,Except.bind]
  cases ClaimTransfer.noticeResults (lettersAt s p r) s.proposal p.payment.stamp (proofsAt s p r) with
  | error => rfl
  | ok rs =>
    simp only
    cases ClaimTransfer.consistentNotice (rs.map fun n => n.state = .absent || n.state = .oldAgain) with
    | error => rfl
    | ok b => cases b <;> rfl
end Former
end Titles
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
