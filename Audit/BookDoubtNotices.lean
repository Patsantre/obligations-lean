import Audit.BookDoubtAction
namespace Obligations.Audit.BookDoubt
open IndependentGuarantee IndependentGuarantee.GuaranteeResponse
open Surety (Moment)
open BookAnnex (file doc Ground Cause reason cost)
open BookUnified (ledger105 burden)
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def requestMsg (attached : Bool) : Examination.Notice String String :=
  ⟨"г","т","банк","наследник",⟨13,1⟩,if attached then [.notify,.copyRequest,.copyAnnex 0 0]
    else [.notify,.copyRequest]⟩

def outstanding (attached : Bool) :=
  (Examination.noticeToPrincipal file "т" [requestMsg attached] start).map
    (fun r => (r.inventoryOpen,(r.duties.filter (fun x => x.doneAt.isNone)).map Examination.NoticeDuty.action))

def letter (who : String) (basis period : Bool) : Message String String :=
  ⟨"г","т","банк",who,start,start,
    .suspension (if basis then [doubt] else []) (if period then some (.until resume) else none)⟩

def sent (first second : Bool) :=
  {plan early (some true) with messages :=
    [letter "фонд" first true,letter "наследник" true second]}

def delivered (first second : Bool) :=
  (notices file (sent first second) start).map fun tasks =>
    tasks.map fun s => (s.completeAt,s.timeliness start)

theorem copy : outstanding true = .ok (false,[]) ∧
    outstanding false = .ok (false,[.copyAnnex 0 0]) := by exact ⟨rfl,rfl⟩

theorem messages :
    delivered true true = .ok [(some start,.timely),(some start,.timely)] ∧
    delivered false false = .ok [(none,.needsFacts),(none,.needsFacts)] := by exact ⟨rfl,rfl⟩

def process (t : Moment) := (handle file (sent true true) t).map fun o => o.map fun r =>
  (r.review.period.first,r.review.period.last,r.review.refusalReasons,r.action)

theorem sequence :
    process start = .ok (some (14,18,[],.suspended debt resume)) ∧
    process resume = .ok (some (14,18,[],.payAfterHold debt)) ∧
    process ⟨14,2⟩ = .ok (some (14,18,[],.ordinary .noBalance)) := by exact ⟨rfl,rfl,rfl⟩

end Obligations.Audit.BookDoubt
