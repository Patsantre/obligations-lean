import Audit.BookOrderMixedInterAgainstPoolLaw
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
namespace Against
namespace Pool
structure PlanData (P A : Type) where
  a : Case P
  alone : A
  duty : Discharge.Duty String P
  params : Option (Params P)

abbrev Plan (P : Type) := PlanData P (Output P)

variable (a : Case P) (o : Output P)

def details (g : Option ClaimTransfer.GrantedPart) (d : Discharge.Duty String P) :
    Option (Option (Params P)) := do
  if o.applied = 0 then return none
  let some part := g | none
  let n := a.history.notice
  let counter ← (a.history.other.findDuty n.active.target).toOption
  let asked ← (counter.range n.active.extent).toOption
  let range ← (d.range n.passive.extent).toOption
  let dates ← (ClaimTransfer.Defences.originalNoticeDates a.history.price.chain a.cut
    {awareness := a.history.awareness}).toOption
  return some ⟨o.holder,asked,AssignedSetoff.intersect part.part range,counter,a.history.basis.arisen,dates⟩

def expand : Option (Plan P) := do
  let (g,d) ← (a.history.price.snapshot a.cut).toOption
  let p ← details a o g d
  return ⟨a,o,d,p⟩

def prepare : Option (Plan P) :=
  match read a with
  | .ok (some z) => if accepted a (fun _ => true) then expand a z else none
  | _ => none

theorem prepared (p : Plan P) :
    prepare a = some p ↔ ∃ z, verified a z ∧ expand a z = some p := by
  have eq (z : Output P) (v : verified a z) : read a = .ok (some z) :=
    (AssignedExecution.exact a z v.1).mp v.2.1
  constructor
  · intro h
    cases t : read a with
    | error => simp [prepare,t] at h
    | ok x =>
      cases x with
      | none => simp [prepare,t] at h
      | some z =>
        simp only [prepare,t] at h
        split at h
        · rename_i k
          obtain ⟨y,g,_⟩ := (accepted_exact ..).mp k
          cases Option.some.inj (Except.ok.inj (t.symm.trans (eq y g)))
          exact ⟨z,g,h⟩
        contradiction
  rintro ⟨z,v,k⟩
  have pass : accepted a (fun _ => true) = true := (accepted_exact ..).mpr ⟨z,v,rfl⟩
  simp only [prepare,eq z v,pass,if_true,k]

theorem corresponds (p : Plan P) (h : prepare a = some p) :
    p.a = a ∧ verified a p.alone ∧ AssignedExecution.restored a p.duty ∧
    (p.params = none ↔ p.alone.applied = 0) := by
  obtain ⟨z,v,k⟩ := (prepared a p).mp h
  cases t : a.history.price.snapshot a.cut with
  | error => simp [expand,t,Except.toOption] at k
  | ok pair =>
    obtain ⟨g,d⟩ := pair
    cases e : details a z g d with
    | none => simp [expand,t,Except.toOption,e] at k
    | some opt =>
      simp [expand,t,Except.toOption,e] at k
      subst p
      refine ⟨rfl,v,⟨g,t⟩,?_⟩
      by_cases m : z.applied = 0
      · simp [details,m] at e; simp [e,m]
      have h' : opt ≠ none := by
        intro bad
        subst opt
        simp [details,m] at e
        split at e <;> simp_all
      exact iff_of_false h' m
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
