import Audit.BookCashCandidate

namespace Obligations.Audit.BookCash
open Consistency Composition PaymentAllocation DesignatedPayment BookWires BookRevaluation
open RecipientPayment ThirdPartyPayment
open Surety (Moment)
variable {K P I B L Q R : Type} {s : Sales K P I} [DecidableEq K] [DecidableEq B] [DecidableEq P]
variable (g : Dossier s B L) (p : Cash s Q R)
open BookRevaluation (Position)
open WireBook WireConsistency
variable (a z : Position) (days : Series)
open FundedSeries FundedSearch ThirdPartyCalendar
open ClaimTransfer.Bargain NoticeDiagnosis
open ReceiptCalendar (Demand)
variable {D : Type} [DecidableEq D] (r : Register D K P)
variable (ev : List (Attribution K P)) (qs : List (Observation P)) (ds : List Demand)
open ClaimTransfer
open ClaimTransfer.Formality
variable (c : Sale K P)
open ClaimTransfer.Priority
variable (x : Contest K P)
variable (e : Receipt K P)
-- Компилируем общий расчёт один раз, без повторной специализации всей цепочки на String.
@[noinline, nospecialize] def decideRace (choice : Option Nat) (breach : Bool) (effect : Effect)
    (risk : Risk K P) (out : Totals) :=
  resolve g p a z days r ev qs ds c x e choice breach effect risk out

end Obligations.Audit.BookCash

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

private theorem unpack {α β : Type} {q : Option α} {f : α → Option β} {v : β}
    (h : (q >>= f) = some v) : ∃ t, q = some t ∧ f t = some v := by
  cases q with
  | none => contradiction
  | some t => exact ⟨t,rfl,h⟩

private theorem ok_of_some {E α : Type} {q : Except E α} {v : α}
    (read : q.toOption = some v) : q = .ok v := by
  cases q <;> simp [Except.toOption] at read ⊢
  exact read

private theorem joined_ok {E α : Type} {q : Except E (Option α)} {v : α}
    (read : q.toOption.join = some v) : q = .ok (some v) := by
  cases q with
  | error => contradiction
  | ok t => exact congrArg Except.ok read

theorem proposal_reads (read : propose g p a r c x e u m mode = some y) :
    postOffset g p a r m mode = .ok (some y.posting) ∧
    runShift g p a r c (afterOffset y.totals y.posting) u = .ok (y.state,y.decision) := by
  unfold propose at read
  obtain ⟨_,_,a1⟩ := unpack read
  obtain ⟨_,_,a2⟩ := unpack a1
  obtain ⟨total,_,a3⟩ := unpack a2
  obtain ⟨offset,post,a4⟩ := unpack a3
  obtain ⟨_,run,last⟩ := unpack a4
  simp only [pure,Option.some.injEq] at last
  subst y
  exact ⟨joined_ok post,ok_of_some run⟩

instance distinctDecidable : Decidable (distinctNotice g p r x u m) := by
  unfold distinctNotice
  infer_instance

def validProposal : Bool :=
  (decideRace g p a z days r ev qs ds c x e choice y.breached y.formality y.priority y.totals ==
    some true) && @decide _ (distinctDecidable g p r x u m) &&
    @decide _ (orderlyDecidable g p r c x (afterOffset y.totals y.posting) u) &&
    decide (y.decision.mode = .replacement) && @decide _ (closedDatesDecidable g p r c x u m h)

def search := (propose g p a r c x e u m mode).filter
  (validProposal g p a z days r ev qs ds c x e u choice m h)

private theorem filtered {α : Type} (q : Option α) (test : α → Bool) (v : α) :
    q.filter test = some v ↔ q = some v ∧ test v = true := by
  cases q with
  | none => simp [Option.filter]
  | some t =>
    cases e : test t <;> simp [Option.filter,e] <;> intro eq <;> subst t <;> simp_all

theorem search_exact (ok : inputs g p a z days) :
    search g p a z days r ev qs ds c x e u choice m mode h = some y ↔ solution g p a z days r ev qs ds c x e u choice m mode h y := by
  unfold search
  rw [filtered]
  simp only [validProposal,decideRace,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨raw,prior,fresh,good,active,dates⟩
    obtain ⟨post,run⟩ := proposal_reads g p a r c x e u m mode y raw
    exact (withOffset_exact g p a z days r ev qs ds c x e _ u choice _ _ _ m mode _ _ _ h ok).mpr
      ⟨prior,fresh,post,good,run,active,dates⟩
  · intro yes
    obtain ⟨prior,fresh,_,valid,_,last⟩ := (withOffset_exact g p a z days r ev qs ds c x e _
      u choice _ _ _ m mode _ _ _ h ok).mp yes
    exact ⟨propose_complete g p a z days r ev qs ds c x e u choice m mode h y ok yes,prior,fresh,valid,last⟩

end Obligations.Audit.BookCash
