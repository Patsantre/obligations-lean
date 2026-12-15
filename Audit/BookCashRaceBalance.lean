import Audit.BookCashRisk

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

structure Totals where
  credited : Nat
  due : Nat
  discharged : Nat
  received : Nat
  deriving DecidableEq, Repr

def adjusted (n : Nat) : ClaimTransfer.Entry K (Posting K P Unit) :=
  {row g p a r e with event := .protectedAtOther c.buyer (gross (s := s) e) n}

def finalState := TurnoverCalendar.ledger (FundedSeries.book (history g p a) r)
  (NoticeCopies.letters r.copies) r.through

def award := (race g p a r c x).adjudicated r.through r.through x.decisions
def account := (race g p a r c x).positionAt r.through r.through x.decisions

def consistent (out : Totals) (doc : Bargain.Book K P Unit) (v : Bargain.Position K P Unit)
    {n : Nat} (b : ChainState K P n) :=
  doc.contract.id = c.id ∧ doc.history.payments = r.payments ∧
  r.payments.find? (fun w => w.id == e.id) = some (adjusted g p a r c e out.credited) ∧ out.credited ≤ e.amount ∧
  v.right = (soldClaim g p a r).id ∧ v.debtor = s.buyer ∧ v.holder = some c.buyer ∧
  v.original = 0 ∧ v.elsewhere = 0 ∧ v.byIdentity = 0 ∧
  v.assigned = out.due ∧ v.discharged = out.discharged ∧ v.actuallyReceived = out.received ∧
  b.account.holder = c.buyer ∧ b.account.holderBalance = out.due ∧
  b.account.discharged = out.discharged ∧ b.account.receivedBy c.buyer = out.received ∧
  b.account.retained = ((days g.horizon.cut.day).debts p.tender.contract).principal

instance consistentDecidable (out : Totals) (doc : Bargain.Book K P Unit)
    (v : Bargain.Position K P Unit) {n : Nat} (b : ChainState K P n) :
    Decidable (consistent g p a days r c e out doc v b) := by
  unfold consistent
  infer_instance

def compareBooks (out : Totals) : Option Bool := do
  let doc ← (award g p a r c x).toOption.join
  let v ← (account g p a r c x).toOption.join
  let b ← (finalState g p a r).toOption
  return decide (consistent g p a days r c e out doc v b)

def sameBooks (out : Totals) :=
  ∃ doc v b, award g p a r c x = .ok (some doc) ∧ account g p a r c x = .ok (some v) ∧
    finalState g p a r = .ok b ∧ consistent g p a days r c e out doc v b

theorem compare_exact (out : Totals) :
    compareBooks g p a days r c x e out = some true ↔ sameBooks g p a days r c x e out := by
  unfold compareBooks sameBooks
  cases award g p a r c x with
  | error => simp [Except.toOption,bind,Option.bind,Option.join]
  | ok doc =>
    cases doc with
    | none => simp [Except.toOption,bind,Option.bind,Option.join]
    | some doc =>
      cases account g p a r c x with
      | error => simp [Except.toOption,bind,Option.bind,Option.join]
      | ok v =>
        cases v <;> cases finalState g p a r <;>
          simp [Except.toOption,bind,Option.bind,Option.join,pure]

theorem final_read (known : fixed r)
    (b : Assessment (FundedApplications.Input K P) Unit) (y : Continuation g p a r ds)
    (legal : (FundedApplications.model (history g p a) r ev (cut ds)).admissible b)
    (w : Witness (FundedApplications.model (history g p a) r ev (cut ds)) b y)
    (j : Dates ds) (time : cut ds j = r.through) :
    finalState g p a r = .ok (y.views j).state := by
  have eq := fixed_list known legal.1.2.2.2.2.1
  obtain ⟨⟨_,_,views⟩,_⟩ := (ParagraphSources.Applications.dated_iff ..).mp w
  have read := (views j).2.1
  rw [eq,time] at read
  exact read

end Obligations.Audit.BookCash
