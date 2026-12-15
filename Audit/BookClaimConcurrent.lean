import Audit.BookClaimCreditsModel
namespace Obligations.Audit.BookClaimConcurrent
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

def offset (key : Key) (id : String) (t : Nat) (p : Portion) : Row :=
  ⟨key,id,day t,.part p,.decided true (day 20),.setoff "n"⟩
def ending (c : Hist) (id : String) (t : Nat) (p : Portion) : Event :=
  ⟨c.schedule.ref,id,day t,p,.otherDischarge,.decided true (day 20)⟩

theorem readOffset (d : D) (b : Ledger) (key : Key) (rs : List Row)
    (c : Hist) (same : c.schedule.ref = d.case.schedule.ref)
    (id : String) (t : Nat) (p : Portion)
    (clear : fresh rs (offset key id t p)) (old : unused c id)
    (range : d.range (.part p) = .ok p)
    (start : (day t).before c.schedule.opens = false)
    (paid : c.schedule.paid = []) :
    ∃ out, d.readRow b key (day 20) rs (offset key id t p) c same = .ok out ∧
      out.val.val = {c with ends := ending c id t p :: c.ends} := by
  unfold fresh at clear
  unfold Duty.readRow
  simp only [clear,Bool.false_eq_true,if_false]
  simp only [bind,Except.bind,pure,Except.pure]
  split
  · rename_i e eq
    change d.range (.part p) = .error e at eq
    rw [range] at eq
    contradiction
  · rename_i q eq
    have qp : p = q := Except.ok.inj (range.symm.trans eq)
    subst q
    simp only [paid,List.any_nil,Bool.and_false,Bool.false_eq_true,if_false,bind,Except.bind,pure,Except.pure]
    have fact : Delay.together [(offset key id t p).ground.applies key (day 20),
        (offset key id t p).happened.atTime (day 20)] = some true := by
      simp [offset,Ground.applies,ClaimTransfer.Statutory.Evidence.atTime,day,Surety.Moment.before,Delay.together]
    unfold unused at old
    split <;> rename_i y hy <;> rw [fact] at hy <;>
      simp only [insertEnd,HistoryFrom.start,offset,old,start,Bool.false_eq_true,if_false,
        pure,Except.pure,bind,Except.bind] at hy
    · contradiction
    · have val : y.val = {c with ends := ending c id t p :: c.ends} := by
        rw [← Except.ok.inj hy]
        rfl
      simp only [offset]
      exact ⟨_,rfl,val⟩

end Obligations.Audit.BookClaimConcurrent
