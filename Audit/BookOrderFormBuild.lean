import Audit.BookOrderFormOrigin
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem buildIn {ar : Archive P} (src : Backs z o s ar) (till : TillLink z.till z.q) (pass : read z rows o = some s) :
    ∃ d : Draft ar rows, Built z rows o s d := by
  obtain ⟨n,a,b,computedSale,before,after,ok⟩ := (read_exact ..).mp pass
  simp only [localTest,Bool.and_eq_true,decide_eq_true_eq,Intake.other_exact,
    Intake.review_exact,Intake.resale_exact,Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨profile,_,_⟩,_⟩,checks⟩,bounds⟩,review⟩,deal⟩,acct,found⟩ := ok
  obtain ⟨courtOk,actor,fault,connected,clause,price,attempt,⟨path,_,pathOK⟩,job,fin⟩ := checks
  obtain ⟨ord,cap,link,bond,prior,_⟩ := review
  have title := (Intake.account_exact ..).mp found
  have doc := document_forced _ _ _ _ _ _ _ deal title
  obtain ⟨ex,pause,resumed⟩ := Intake.resume_from_bank z.bank
  let file := issueFrom z.p z.q z.terms b z.other z.contract a rows z.cut z.day s
    z.comparison z.actor z.facts z.closed z.hearing z.transfer o n z.deal acct
    z.bank.ledger z.bank.candidate z.bank.rates z.bank.award ex pause z.bank.loss z.bank.established
    z.bank.bound z.bank.verified z.difference z.price z.side z.damage path z.attempt
    z.group z.job z.exchange z.till z.fin ar courtOk profile computedSale before after ord cap
    link fault connected bond actor prior deal title fin z.bank.checked clause resumed till job price
    pathOK attempt doc bounds src.paymentIn src.saleIn src.bankIn src.courtIn src.amountIn
  refine convert z rows o s profile file rfl rfl rfl rfl rfl src ?_
  intro pen allowed
  exact ⟨rfl,rfl,rfl,issueFrom_risk z.p z.q z.terms b z.other z.contract a rows z.cut z.day s
    z.comparison z.actor z.facts z.closed z.hearing z.transfer o n z.deal acct
    z.bank.ledger z.bank.candidate z.bank.rates z.bank.award ex pause z.bank.loss z.bank.established
    z.bank.bound z.bank.verified z.difference z.price z.side z.damage path z.attempt
    z.group z.job z.exchange z.till z.fin ar courtOk profile computedSale before after ord cap
    link fault connected bond actor prior deal title fin z.bank.checked clause resumed till job price
    pathOK attempt doc bounds src.paymentIn src.saleIn src.bankIn src.courtIn src.amountIn pen allowed⟩

theorem build (till : TillLink z.till z.q) (pass : read z rows o = some s) :
    ∃ d : Draft (archive z o s) rows, Built z rows o s d := by
  obtain ⟨_,_,_,_,_,_,ok⟩ := (read_exact ..).mp pass
  simp only [localTest,Bool.and_eq_true] at ok
  exact buildIn z rows o s ⟨paid z o s,sold z o s ok.1.1.1.1.1.2,bank z o s,
    court z o s,amount z o s⟩ till pass

end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
