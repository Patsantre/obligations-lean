import Audit.BookClaimConcurrent
namespace Obligations.Audit.BookClaimConcurrentRun
open BookClaimSetoff (Timing basisDay)
open BookClaimSetoffCase (data link u balances)
open BookClaimMixedTests (r)
open BookClaimRationalOrder (Trial)
open BookClaimCessionTests (buyer)
open BookOverdue (day)
open BookPointLinks (Receipt)
open BookClaimOpening (Key source)
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
open BookClaimBook BookClaimHistory
open Discharge
open Subsidiary (Portion)
open BookClaimHistoryRun BookClaimHistoryRows BookClaimHistoryRead BookClaimHistoryPosition
open Delay (Side)
open BookClaimHistoryCalc PortionPartitionConsistency
open BookClaimHistoryCover
open Delay (Case Entry)
open Surety (Moment)
open BookClaimCredits BookClaimCreditsPosition
open BookClaimCreditsDates
open BookClaimCreditsEvents
open BookClaimCreditsRead
open BookClaimConcurrent

variable (d : D) (b : Ledger) (key : Key) (rs : List Row) (id : String) (p : Portion)

def init (c : Hist) (id : String) (p : Portion) :=
  {c with ends := ending c id 12 p :: c.ends}

theorem process (clean : b.proofs = []) (paid : d.case.schedule.paid = [])
    (clear : fresh rs (offset key id 12 p)) (old : unused d.case id)
    (range : d.range (.part p) = .ok p)
    (start : (day 12).before d.case.schedule.opens = false)
    (selected xs : List Row) (out : Hist)
    (order : selected = offset key id 12 p :: xs)
    (tail : Path d key rs (init d.case id p) xs out) :
    ∃ v, d.readRows b key (day 20) rs selected selected (HistoryFrom.start _ _)
      (fun _ m => .inl m) = .ok v ∧ v.val.val = out := by
  subst selected
  obtain ⟨a,h,v⟩ := readOffset d b key rs d.case rfl id 12 p clear old range start paid
  change d.readRow b key (day 20) rs (offset key id 12 p) (HistoryFrom.start d.case (day 20)).val rfl = .ok a at h
  rw [Duty.readRows]
  simp only [h,bind,Except.bind]
  apply run d b key rs clean _ _ out xs tail paid _ v

theorem posted (xs : List Row) (out : Hist)
    (found : b.findDuty key = .ok d)
    (complete : d.case.schedule.completeThrough.before (day 20) = false)
    (clean : b.proofs = []) (paid : d.case.schedule.paid = []) (pacts : b.pacts = [])
    (picked : pick b key 20 = rs)
    (clear : fresh rs (offset key id 12 p)) (old : unused d.case id)
    (range : d.range (.part p) = .ok p)
    (start : (day 12).before d.case.schedule.opens = false)
    (order : rs.eraseDups = offset key id 12 p :: xs)
    (path : Path d key rs (init d.case id p) xs out) :
    b.history key (day 20) (day 20) = .ok (finish out 20) := by
  subst rs
  obtain ⟨v,h,rfl⟩ := process d b key _ id p clean paid clear old range start _ xs out order path
  unfold pick at h
  have early : (day 20).before (day 20) = false := rfl
  simp only [Book.history,found,Duty.readHistory,Duty.readRecordedHistory,early,complete,
    Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure,h,pacts]
  rfl

end Obligations.Audit.BookClaimConcurrentRun
