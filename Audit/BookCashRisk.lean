import Audit.BookCashRace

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

structure Receipt (K P : Type) where
  id : K
  time : Moment
  recipient : P
  amount : Nat

variable (e : Receipt K P)

def gross : Payment P Unit := ⟨s.buyer,e.recipient,(),e.amount,false⟩

def row : ClaimTransfer.Entry K (Posting K P Unit) :=
  ⟨(soldClaim g p a r).id,e.id,e.time,.pay (gross (s := s) e)⟩

def selected := rowsThrough (soldClaim g p a r).id (available g p a r) r.through x.rows true

def lookup := (selected g p a r x).toOption.bind fun rows => rows.find? (fun v => v.id == e.id)

def riskInput (later : List (Grant K P)) :
    Assessment (AssignmentRiskConsistency.History K P Unit) Unit :=
  ⟨⟨(soldClaim g p a r).id,p.payer,gross (s := s) e,winner g p a r c,later,x.facts,x.complete⟩,
    e.time,r.through,()⟩

def exposure (later : List (Grant K P)) :=
  let v := (riskInput g p a r c x e later).history
  (Priority.Order.mk (some v.first) later).paymentRisk v.right v.assignor v.payment e.time
    x.facts x.complete r.through

def readRisk : Option (Risk K P) := do
  let order ← (competition g p a r c x e.time).toOption
  if order.first = some (winner g p a r c) ∧ earliest (winner g p a r c) order.laterGrants = true ∧
      lookup g p a r x e = some (row g p a r e) ∧ 0 < e.amount then
    (exposure g p a r c x e order.laterGrants).toOption.join
  else none

def riskLaw (v : Risk K P) :=
  lookup g p a r x e = some (row g p a r e) ∧ 0 < e.amount ∧
  ∃ later, competition g p a r c x e.time = .ok ⟨some (winner g p a r c),later⟩ ∧
    leads (winner g p a r c) later ∧
    (AssignmentRiskConsistency.model K P Unit).admissible (riskInput g p a r c x e later) ∧
    Witness (AssignmentRiskConsistency.model K P Unit) (riskInput g p a r c x e later) v ∧
    (race g p a r c x).riskAt e.id x.facts x.complete r.through r.through = .ok (some v) ∧
    v.earlier = winner g p a r c ∧ v.paidTo = e.recipient ∧ v.amountPaid = e.amount

theorem risk_exact (v : Risk K P) :
    readRisk g p a r c x e = some v ↔ riskLaw g p a r c x e v := by
  constructor
  · intro yes
    unfold readRisk at yes
    cases t : competition g p a r c x e.time with
    | error => rw [t] at yes; contradiction
    | ok order =>
      obtain ⟨first,later⟩ := order
      rw [t] at yes
      simp only [Except.toOption,bind,Option.bind] at yes
      split at yes
      · rename_i h
        obtain ⟨rfl,lead,found,pos⟩ := h
        have got : exposure g p a r c x e later = .ok (some v) := by
          cases u : exposure g p a r c x e later with
          | error => rw [u] at yes; contradiction
          | ok val =>
            rw [u] at yes
            exact congrArg Except.ok yes
        let input := riskInput g p a r c x e later
        have valid := AssignmentRiskConsistency.admissible_of_result input.history e.time r.through v got
        obtain ⟨out,w⟩ := AssignmentRiskConsistency.risk_realizable input valid
        have raw : exposure g p a r c x e later = .ok (some out) := w.2 () () (.report _) rfl
        have eq := Option.some.inj (Except.ok.inj (got.symm.trans raw))
        subst out
        refine ⟨found,pos,later,t,(earliest_iff ..).mp lead,valid,w,?_,w.1.1,w.1.2.1,w.1.2.2.1⟩
        unfold lookup at found
        cases u : selected g p a r x with
        | error => rw [u] at found; contradiction
        | ok rows =>
          rw [u] at found
          have now : r.through.before r.through = false := by simp [Moment.before]
          have rep := AssignmentRiskConsistency.receipt_risk (race g p a r c x) input.history
            e.id r.through r.through rows (row g p a r e) now now u found (.inl rfl) rfl rfl
            (Nat.ne_of_gt pos) rfl t rfl rfl valid
          exact rep.trans ((AssignmentRiskConsistency.payment_risk _ _ _ valid).symm.trans got)
      · contradiction
  · rintro ⟨found,pos,later,t,lead,_,w,_⟩
    have raw : exposure g p a r c x e later = .ok (some v) := w.2 () () (.report _) rfl
    simp [readRisk,t,Except.toOption,found,pos,(earliest_iff ..).mpr lead,raw,bind,Option.bind]

end Obligations.Audit.BookCash
