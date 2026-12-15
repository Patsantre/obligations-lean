import Audit.BookUniversalTrial
import Audit.BookTracePreserve
import Audit.BookOrderFormCommonLinks
namespace Obligations.Audit.BookFill.ArchiveIntake
open Consistency Composition BookReadings BookChronology Identity Events Origin
open Sales.Timed.OrderAudit.FromForm
open Sales.Timed.OrderAudit.FromForm.Common
open Intake Intake.OriginTrace
variable {P B I : Type} [DecidableEq P] [DecidableEq B] {r : Profile}
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable (a : Archive P) (req : Request P B) (p : Packet P B) (v : Result String P)

def saleOK (s : Events.Sale String) :=
  s.paymentDay = p.p.suretyPayment.day ∧ s.sold.day = p.onDay ∧ s.split = v.split

def evidence :=
  (∃ s, Events.saleAt a.journal (debtOf p.p) p.cut p.day = some s ∧ saleOK p v s) ∧
  ∀ n, p.difference = some n → amountAt a (bankId (Events.raw p.bank)) = some n

def checkEvidence :=
  (Events.saleAt a.journal (debtOf p.p) p.cut p.day).any (fun s =>
    decide (s.paymentDay = p.p.suretyPayment.day ∧ s.sold.day = p.onDay ∧ s.split = v.split)) &&
  match p.difference with
  | none => true
  | some n => decide (amountAt a (bankId (Events.raw p.bank)) = some n)

theorem evidence_exact : checkEvidence a p v = true ↔ evidence a p v := by
  unfold checkEvidence evidence
  cases Events.saleAt a.journal (debtOf p.p) p.cut p.day <;>
    cases p.difference <;> simp [Option.any,saleOK]

variable (form : Desk.Form P B)

theorem keys (found : Common.lookup a req form) (ok : Desk.describes form (strip p)) :
    payment a.journal (debtOf p.p) p.p.suretyPayment.day = some p.p ∧
    courtAt a (courtId p.q) = some p.q ∧
    Events.bankAt a (bankId (Events.raw p.bank)) = some (Events.raw p.bank) := by
  obtain ⟨x,q,b,hp,hq,hb,rfl⟩ := found
  have debt := unique_hit a.journal.payments
    (fun p => decide (debtOf p = req.debt ∧ p.suretyPayment.day = req.paid)) x hp
  have court := unique_hit a.courts (fun q => decide (courtId q = req.court)) q hq
  have bank := unique_hit a.banks (fun b => decide (bankId b = req.bank)) b hb
  obtain ⟨m,n⟩ := of_decide_eq_true debt
  have pe : p.p = x := congrArg (fun y : Desk.Form P B => y.p) ok.1
  have qe : p.q = q := congrArg (fun y : Desk.Form P B => y.q) ok.1
  have be : Events.raw p.bank = b := congrArg (fun y : Desk.Form P B =>
    (⟨y.bank.ledger,y.bank.rates,y.bank.loss,y.bank.established⟩ : BankEntry P)) ok.1
  rw [pe,qe,be,m,n,of_decide_eq_true court,of_decide_eq_true bank]
  exact ⟨hp,hq,hb⟩

theorem origin (found : Common.lookup a req form) (ok : Desk.describes form (strip p))
    (h : evidence a p v) {s : Source P r} (m : Matches p v s) : FromArchive a s := by
  obtain ⟨paid,court,bank⟩ := keys _ _ _ _ found ok
  obtain ⟨⟨row,read,day,sold,split⟩,amount⟩ := h
  have run := m.input.1.1
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Events.recorded,m.payments,m.posted,m.cut,m.day]
    refine ⟨paid,?_⟩
    simp [reconstruct,read,day,paid,run,sold,split,Except.toOption]
  · rw [m.bank]; exact bank
  · change courtAt a (courtId s.court) = some s.court
    rw [m.court]; exact court
  rw [m.observed,m.bank]
  exact amount

end Obligations.Audit.BookFill.ArchiveIntake
