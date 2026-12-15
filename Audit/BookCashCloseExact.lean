import Audit.BookCashCloseRun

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

variable (y : Proposal P)

variable (k : Bond P)

variable (j : Attempt String P) (early : Refusal)
variable (status : Support) (n : Nat)
variable (last : StatutoryDebt.Balance P Nat)

variable (f : Closing) (first second : Proposal P) (before after : Nat)

def reconciledBond (t : ClosingResult P) :=
  let (l,b,finalStage,account) := t
  l.2.1 = Support.incoming ∧ b.2.1 = Support.incoming ∧ closingOrder u f l.1 b.1 ∧
  closingFacts p c u finalStage.1 k f l.1 b.1 l.2.2 b.2.2 ∧
  closedBond g p a z days r ev qs ds c x e u m mode h finalStage.1 k j early finalStage.2.1 finalStage.2.2 account f l.1 b.1 l.2.2 b.2.2

theorem reconcile_exact (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) (t : ClosingResult P) :
    runClosing g p a z days r ev qs ds c x e u m mode h k f = some t ↔
      reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f t := by
  obtain ⟨⟨l,s₁,a₁⟩,⟨b,s₂,a₂⟩,⟨v,s₃,a₃⟩,account⟩ := t
  rw [closing_read]
  constructor
  · rintro ⟨first,second,chrono,facts,res⟩
    exact ⟨first,second,chrono,facts,(closing_exact g p a z days r ev qs ds c x e u m mode h v k j early s₃ a₃ account f l b a₁ a₂
      ok iso ready facts).mpr res⟩
  · rintro ⟨first,second,chrono,facts,res⟩
    exact ⟨first,second,chrono,facts,(closing_exact g p a z days r ev qs ds c x e u m mode h v k j early s₃ a₃ account f l b a₁ a₂
      ok iso ready facts).mp res⟩

theorem reconcile_unique (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j)
    (v w : ClosingResult P) (left : reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f v)
    (right : reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f w) : v = w := by
  have spec := reconcile_exact g p a z days r ev qs ds c x e u m mode h k j early f ok iso ready
  exact Option.some.inj (((spec v).mpr left).symm.trans ((spec w).mpr right))

theorem reconcile_none (ok : inputs g p a z days)
    (iso : isolated g p days early) (ready : attemptReady g days j) :
    runClosing g p a z days r ev qs ds c x e u m mode h k f = none ↔
      ¬ ∃ t, reconciledBond g p a z days r ev qs ds c x e u m mode h k j early f t := by
  simp only [← reconcile_exact g p a z days r ev qs ds c x e u m mode h k j early f ok iso ready]
  cases runClosing g p a z days r ev qs ds c x e u m mode h k f <;> simp

end Obligations.Audit.BookCash
