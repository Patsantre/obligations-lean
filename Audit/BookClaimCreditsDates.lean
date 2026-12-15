import Audit.BookClaimCreditsPosition
namespace Obligations.Audit.BookClaimCreditsDates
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

def events (h : Hist) := h.ends.filter (·.ref == h.schedule.ref)
def dates (h : Hist) :=
  (h.schedule.paid.map (·.when) ++ ((events h).filter
    (·.reason == Delay.EndReason.performance)).map (·.when)).eraseDups
def mixed (h : Hist) (t : Moment) :=
  (events h).any (fun e => e.when == t && e.reason != Delay.EndReason.performance) ||
    h.interruptions.any (fun w => w.starts == t || w.resumes == some t)
def regular (h : Hist) :=
  dates h = [day 12,day 11] ∧
  mixed h (day 11) = false ∧ mixed h (day 12) = false ∧
  (day 11).before h.schedule.opens = false ∧ (day 12).before h.schedule.opens = false ∧
  (day 11 == h.schedule.opens) = false ∧ (day 12 == h.schedule.opens) = false

def amount (h : Hist) (p : Portion) (d : Nat) (side : Side) (n : Nat) :=
  ∃ v, h.position p (day d) (day 20) side = .ok v ∧ v.outstanding = n

def moves (h : Hist) (p : Portion) (initial mid final : Nat) :=
  amount h p 11 .beforeEvent initial ∧ amount h p 11 .atEvent mid ∧
  amount h p 12 .beforeEvent mid ∧ amount h p 12 .atEvent final

def line (d n : Nat) : List Entry := if n > 0 then [⟨day d,n⟩] else []

theorem calendar (l : Ledger) (key : Key) (d : D) (ext : Extent) (p : Portion) (h : Hist)
    (initial mid final : Nat)
    (found : l.findDuty key = .ok d) (range : d.range ext = .ok p)
    (read : l.history key (day 20) (day 20) = .ok h)
    (ok : regular h) (vals : moves h p initial mid final) :
    l.performanceCredits key ext (day 20) (day 20) =
      .ok (line 11 (initial-mid) ++ line 12 (mid-final)) := by
  obtain ⟨times,f,g,a,b,i,j⟩ := ok
  obtain ⟨⟨u,hu,rfl⟩,⟨v,hv,rfl⟩,⟨w,hw,eq⟩,⟨x,hx,rfl⟩⟩ := vals
  unfold dates events at times
  unfold mixed events at f g
  have y : (day 20).before (day 11) = false := rfl
  have z : (day 20).before (day 12) = false := rfl
  simp only [Book.performanceCredits,found,range,read,times,bind,Except.bind,pure,Except.pure,
    List.forIn_cons,List.forIn_nil,hu,hv,hw,hx,Except.map,eq,f,g,a,b,i,j,y,z,
    Bool.false_eq_true,if_false]
  by_cases m : u.outstanding - v.outstanding > 0 <;>
    by_cases n : v.outstanding - x.outstanding > 0 <;> simp [line,m,n]

end Obligations.Audit.BookClaimCreditsDates
