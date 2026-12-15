import Audit.BookTraceData
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

namespace OriginTrace
open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)
set_option maxHeartbeats 800000
set_option maxRecDepth 8192


variable (d : Data z)
structure Built (y : Option Nat) where
  source : Origin.Source Party z.q.reading
  anchor : anchored source
  movable : adjustable source
  court : source.court = z.q
  choice : source.penalty = y
  bank : source.bank = z.bank
  observed : source.difference = z.difference
  payments : source.book.p = z.p
  posted : source.book.out = receive d.result.out z.onDay d.result.split
  before : source.book.a = d.result.before
  after : source.book.b = d.result.after
  other : source.book.other = z.other
  cut : source.book.cut = z.cut
  day : source.book.day = z.day
  amount : source.book.amount = d.result.amount
  terms : source.book.terms = z.terms

noncomputable def buildAt (y : Option Nat) (allowed : BookSanctions.allowed z.q y) :
    Built z d y := by
  let v := d.result
  have good := d.input
  obtain ⟨good,court,actor,fault,connected,clause,priceOK,attemptOK,_,jobOK,finOK⟩ := good
  obtain ⟨run,before,after,ord,cap,link,bond,initial,sale,deal,title⟩ := good
  let source := Origin.build z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    y z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    d.report d.pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage d.path z.attempt z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    d.event d.checks.till jobOK priceOK d.accepted attemptOK (document_forced z.p v.split z.transfer z.onDay z.cut z.deal v.account deal title) allowed d.bounds
  have anchor := Origin.anchor_build z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    y z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    d.report d.pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage d.path z.attempt z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    d.event d.checks.till jobOK priceOK d.accepted attemptOK allowed d.bounds
  have move := Origin.rebuild z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    y z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    d.report d.pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage d.path z.attempt z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    d.event d.checks.till jobOK priceOK d.accepted attemptOK allowed d.bounds
  exact ⟨source,anchor,move,Eq.refl z.q,Eq.refl y,Eq.refl z.bank,Eq.refl z.difference,
    Eq.refl z.p,Eq.refl (receive v.out z.onDay v.split),Eq.refl v.before,Eq.refl v.after,
    Eq.refl z.other,Eq.refl z.cut,Eq.refl z.day,Eq.refl v.amount,Eq.refl z.terms⟩

end OriginTrace
end Obligations.Audit.BookFill.Intake
