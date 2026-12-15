import Audit.BookOrderMixedInterAgainstPoolLiveSplitRoundAgendaFlowTitleDatePay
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
namespace Live
open Subsidiary (Portion)
namespace Split
namespace Round
namespace Agenda
namespace Funds
namespace Flow
namespace Title
namespace Dated
structure Journal (P : Type) where
  stock : Inventory P := fun _ => none
  parts : List (LotKey P) := []
  posted : List (Posting P) := []
  plan : List (Instruction P) := []
  retained : List Nat := []

def openWire (f : CaseFile P) (w : Journal P) (x : Wire P) : Journal P :=
  let v := (f.base.evidence x.id).getD {}
  let k : LotKey P := ((x.id,.refund,x.payment.recipient,x.payment.payer),none)
  let j : LotKey P := ((x.id,.excess,x.payment.recipient,x.payment.payer),none)
  {w with stock := replaceAt (replaceAt w.stock k ⟨x.payment.payer,[],v.refund⟩) j ⟨x.payment.payer,[],v.excess⟩,
          parts := k :: j :: w.parts}

def keep (w : Journal P) (n : Nat) (x : Instruction P) :=
  {w with plan := x :: w.plan,retained := n :: w.retained}

def record (w : Journal P) (p : Posting P) (z : Inventory P) :=
  let u := {w with stock := z,posted := p :: w.posted}
  if p.credited then keep u p.number (.route p.request.id p.part.holder) else u

def select (f : CaseFile P) (x : Funds.Transfer P) : Order P :=
  (f.orders.find? (fun o => o.id == x.id)).getD ⟨x.id,x.recipient,none,.all⟩

variable (f : CaseFile P) (c : Clock)
def step (w : Journal P) : Row P → Option (Journal P)
  | .sale s => do
    let z ← split w.stock s
    return {w with stock := z,parts := (s.deed.key,some s.deed.id) :: w.parts, plan := .assign s.deed :: w.plan}
  | .act (i,.ordinary (.wire x)) => some (keep (openWire f w x) i .next)
  | .act (i,.ordinary _) => some (keep w i .next)
  | .act (i,.send x) =>
    if refundable (paymentKey x) then
      (pay f c w.stock i x (select f x)).map fun t => record w t.1 t.2
    else some (keep w i .next)

def run : Journal P → List (Row P) → Option (Journal P)
  | w,[] => some w
  | w,x :: xs => (step f c w x).bind fun y => run y xs

def safe (w : Journal P) := ∀ p ∈ w.posted, correct f c p

theorem advance_safe (w z : Journal P) (x : Row P)
    (s : safe f c w) (h : step f c w x = some z) : safe f c z := by
  cases x with
  | sale d =>
    cases t : split w.stock d <;> simp [step,t] at h
    subst z; exact s
  | act a =>
    obtain ⟨i,x⟩ := a
    cases x with
    | ordinary x => cases x <;> cases Option.some.inj h <;> exact s
    | send x =>
      simp only [step] at h
      split at h
      · cases t : pay f c w.stock i x (select f x) with
        | none => simp [t] at h
        | some a =>
          obtain ⟨p,y⟩ := a
          simp [t] at h
          subst z
          have ok := (payment_exact _ _ _ _ _ _ _ _ t).1
          have g : ∀ a ∈ p :: w.posted, correct f c a := List.forall_mem_cons.mpr ⟨ok,s⟩
          cases e : p.credited <;> simpa only [safe,record,keep,e,↓reduceIte,Bool.false_eq_true] using g
      cases Option.some.inj h; exact s

theorem all_safe (w z : Journal P) (xs : List (Row P))
    (s : safe f c w) (h : run f c w xs = some z) : safe f c z := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; exact s
  | cons x xs ih =>
    cases t : step f c w x with
    | none => simp [run,t] at h
    | some y =>
      simp only [run,t,Option.bind] at h
      exact ih _ (advance_safe _ _ _ _ _ s t) h
end Dated
end Title
end Flow
end Funds
end Agenda
end Round
end Split
end Live
end Pool
end Against
end TimedReplay
end Interleave

end Proceedings

end Obligations.Audit.BookFill.Sales.Timed.OrderAudit.Timeline.Mixed
