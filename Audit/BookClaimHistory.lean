import Audit.BookClaimBookModel
namespace Obligations.Audit.BookClaimHistory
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
open BookClaimBook
open Discharge
open Subsidiary (Portion)
abbrev Row := Record String String
abbrev Event := Delay.EndOfPerformance String String
abbrev Hist := Delay.Case String String
abbrev Ledger := Discharge.Book String String
abbrev D := Duty String String

def item (key : Key) (id : String) (t : Nat) (p : Portion) : Row :=
  let ok := ClaimTransfer.Statutory.Evidence.decided true (day t)
  ⟨key,id,day t,.part p,ok,.performance ok ok⟩
def event (c : Hist) (x : Row) (p : Portion) : Event :=
  ⟨c.schedule.ref,x.id,x.when,p,.performance,.decided true (day 20)⟩

def fresh (rs : List Row) (x : Row) :=
  rs.any (fun y => y.id == x.id && x != y) = false
def unused (c : Hist) (id : String) :=
  c.ends.find? (fun x => x.ref == c.schedule.ref && x.id == id) = none

theorem step (d : D) (b : Ledger) (key : Key) (rs : List Row)
    (c : Hist) (same : c.schedule.ref = d.case.schedule.ref)
    (id : String) (t : Nat) (p : Portion)
    (clear : fresh rs (item key id t p)) (old : unused c id)
    (range : d.range (.part p) = .ok p)
    (start : (day t).before c.schedule.opens = false)
    (seen : (day 20).before (day t) = false)
    (clean : b.proofs = []) (paid : c.schedule.paid = []) :
    ∃ out, d.readRow b key (day 20) rs (item key id t p) c same = .ok out ∧
      out.val.val = {c with ends := event c (item key id t p) p :: c.ends} := by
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
    have fact : Delay.together [(item key id t p).ground.applies key (day 20),
        (item key id t p).happened.atTime (day 20)] = some true := by
      simp [item,Ground.applies,ClaimTransfer.Statutory.Evidence.atTime,seen,anyOf,Delay.together]
    unfold unused at old
    split <;> rename_i y hy <;> rw [fact] at hy <;>
      simp only [insertEnd,HistoryFrom.start,item,old,start,Bool.false_eq_true,if_false,
        pure,Except.pure,bind,Except.bind] at hy
    · contradiction
    · have val : y.val = {c with ends := event c (item key id t p) p :: c.ends} := by
        rw [← Except.ok.inj hy]
        rfl
      simp only [clean]
      exact ⟨_,rfl,val⟩

end Obligations.Audit.BookClaimHistory
