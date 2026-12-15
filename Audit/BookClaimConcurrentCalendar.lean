import Audit.BookClaimConcurrentBook
namespace Obligations.Audit.BookClaimConcurrentCalendar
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
open BookClaimConcurrentRun
open BookClaimConcurrentBook

def cash (h : Hist) : Hist :=
  {h with interruptions := (h.interruptions.filter (·.starts != day 12)).map (fun w =>
    if w.resumes == some (day 12) then {w with resumes := none} else w), ends := h.ends.filter (fun e => e.when != day 12 || e.reason == Delay.EndReason.performance)}

def other (h : Hist) : Hist :=
  {h with schedule := {h.schedule with paid := h.schedule.paid.filter (·.when != day 12)}, ends := h.ends.filter (fun e => e.when != day 12 || e.reason != Delay.EndReason.performance)}

def concurrent (h : Hist) :=
  dates h = [day 12,day 11] ∧
  mixed h (day 11) = false ∧ mixed h (day 12) = true ∧
  (day 11).before h.schedule.opens = false ∧ (day 12).before h.schedule.opens = false ∧
  (day 11 == h.schedule.opens) = false ∧ (day 12 == h.schedule.opens) = false


theorem calendar (l : Ledger) (key : Key) (d : D) (ext : Extent) (p : Portion) (h : Hist)
    (initial mid final : Nat)
    (found : l.findDuty key = .ok d) (range : d.range ext = .ok p)
    (read : l.history key (day 20) (day 20) = .ok h)
    (ok : concurrent h) (vals : moves h p initial mid final)
    (money rest : Nat) (hc : amount (cash h) p 12 .atEvent money)
    (ho : amount (other h) p 12 .atEvent rest)
    (equal : mid-money = rest-final) :
    l.performanceCredits key ext (day 20) (day 20) =
      .ok (line 11 (initial-mid) ++ line 12 (mid-money)) := by
  obtain ⟨times,f,g,a,b,i,j⟩ := ok
  obtain ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,⟨w,hw,eq⟩,⟨x,hx,rfl⟩⟩ := vals
  obtain ⟨m,hm,rfl⟩ := hc
  obtain ⟨n,hn,rfl⟩ := ho
  unfold cash at hm
  unfold other at hn
  have agree : (v.outstanding - m.outstanding != n.outstanding - x.outstanding) = false := by
    simp [equal]
  unfold dates events at times
  unfold mixed events at f g
  have y : (day 20).before (day 11) = false := rfl
  have z : (day 20).before (day 12) = false := rfl
  simp only [Book.performanceCredits,found,range,read,times,bind,Except.bind,pure,Except.pure,
    hm,hn,agree,if_true,List.forIn_cons,List.forIn_nil,hu,hv,hw,hx,Except.map,eq,f,g,a,b,i,j,y,z,
    Bool.false_eq_true,if_false]
  by_cases pos : u.outstanding - v.outstanding > 0 <;>
    by_cases next : v.outstanding - m.outstanding > 0 <;> simp [line,pos,next]

end Obligations.Audit.BookClaimConcurrentCalendar
