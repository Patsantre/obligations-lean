import Audit.BookCashOutcome

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {P I B L Q R : Type} {s : Sales String P I} [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D String P)
variable (ev : List (Attribution String P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale String P)
open ClaimTransfer.Priority
variable (x : Contest String P)
variable (e : Receipt String P)
open DebtAssumption
open AssignedSetoff (Reading)
variable (out : Totals) (u : Shift String P)
variable (choice : Option Nat) (breach : Bool) (effect : Effect) (risk : Risk String P)
variable (m : Offset P) (mode : AssignedSetoff.Reading) (o : AssignedSetoff.Result P)
variable (b : Running String P o.holderRemaining) (v : Decision) (h : Estate String P)

def inferTotals : Option Totals := do
  let v ← (account g p a r c x).toOption.join
  let w ← r.payments.find? (fun w => w.id == e.id)
  match w.event with
  | .protectedAtOther _ _ n => some ⟨n,v.assigned,v.discharged,v.actuallyReceived⟩
  | _ => none

theorem inferTotals_complete (books : sameBooks g p a days r c x e out) :
    inferTotals g p a r c x e = some out := by
  obtain ⟨_,v,_,_,read,_,_,_,rowEq,_,_,_,_,_,_,_,due,paid,received,_⟩ := books
  unfold inferTotals
  rw [read,rowEq]
  simp [Except.toOption,Option.join,bind,Option.bind,adjusted,due,paid,received]

structure Proposal (P : Type) where
  breached : Bool
  formality : Effect
  priority : Risk String P
  totals : Totals
  posting : AssignedSetoff.Result P
  state : Running String P posting.holderRemaining
  decision : Decision

def propose : Option (Proposal P) := do
  let effect ← (result g p a r c).toOption
  let risk ← readRisk g p a r c x e
  let total ← inferTotals g p a r c x e
  let offset ← (postOffset g p a r m mode).toOption.join
  let pair ← (runShift g p a r c (afterOffset total offset) u).toOption
  return ⟨broken g p a r c,effect,risk,total,offset,pair.1,pair.2⟩

variable (y : Proposal P)
def solution :=
  withOffset g p a z days r ev qs ds c x e y.totals u choice y.breached y.formality
    y.priority m mode y.posting y.state y.decision h

theorem propose_complete (ok : inputs g p a z days)
    (yes : solution g p a z days r ev qs ds c x e u choice m mode h y) :
    propose g p a r c x e u m mode = some y := by
  have prior := yes.1
  obtain ⟨_,bad,_,doc,_⟩ := (transfer_exact g p a z days r ev qs ds c ok prior.2.1
    prior.1 _ _ _).mp prior.2.2.1
  have priority := (risk_exact g p a r c x e _).mpr prior.2.2.2.1
  have totals := inferTotals_complete g p a days r c x e _ prior.2.2.2.2.1
  obtain ⟨_,_,post,_,run,_,_⟩ := (withOffset_exact g p a z days r ev qs ds c x e _
    u choice _ _ _ m mode _ _ _ h ok).mp yes
  unfold propose
  rw [doc,priority,totals,post,bad]
  simp only [Except.toOption,Option.join,bind,Option.bind,id]
  rw [run]
  rfl

end Obligations.Audit.BookCash
