import Audit.BookIntakePacket
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]

open Origin Versions
variable {Bank : Type} [DecidableEq Bank] (z : Packet Party Bank)

set_option maxHeartbeats 400000
set_option maxRecDepth 8192

structure Matches {r : Profile} (v : Result String Party) (s : Source Party r) : Prop where
  input : verified z v
  anchor : anchored s
  movable : adjustable s
  court : s.court = z.q
  choice : s.penalty = Events.decideAmount z.q z.wish
  bank : s.bank = z.bank
  observed : s.difference = z.difference
  payments : s.book.p = z.p
  posted : s.book.out = receive v.out z.onDay v.split
  before : s.book.a = v.before
  after : s.book.b = v.after
  cut : s.book.cut = z.cut
  day : s.book.day = z.day
  amount : s.book.amount = v.amount
  terms : s.book.terms = z.terms

theorem construct (localOK : LocalChecks z) (v) (good : verified z v) (bounds : within z = true) :
    ∃ s : Source Party z.q.reading, Matches z v s := by
  have original := good
  obtain ⟨good,court,actor,fault,connected,clause,priceOK,attemptOK,⟨path,_,pathOK⟩,jobOK,finOK⟩ := good
  obtain ⟨ex,pause,resumeOK⟩ := resume_from_bank z.bank
  obtain ⟨run,before,after,ord,cap,link,bond,initial,sale,deal,title⟩ := good
  have allowed := (Events.selection z.q court z.wish).1
  have anchor := Origin.anchor_build z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    (Events.decideAmount z.q z.wish) z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    ex pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage path z.attempt z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    resumeOK localOK.till jobOK priceOK pathOK attemptOK allowed bounds
  have move := Origin.rebuild z.p z.q z.terms v.after z.other z.contract v.before v.out z.cut z.day v.amount
    (Events.decideAmount z.q z.wish) z.comparison z.actor z.facts z.closed z.hearing v.pool z.cash
    z.onDay v.split z.transfer z.deal v.account z.bank.ledger z.bank.candidate z.bank.rates z.bank.award
    ex pause z.bank.loss z.bank.established z.bank.bound z.bank.verified z.difference
    z.price z.side z.damage path z.attempt z.group z.job z.exchange z.till z.fin
    court run before after ord cap link fault connected
    bond sale actor initial deal title finOK z.bank.checked clause
    resumeOK localOK.till jobOK priceOK pathOK attemptOK allowed bounds
  exact ⟨_,original,anchor,move,Eq.refl z.q,Eq.refl (Events.decideAmount z.q z.wish),Eq.refl z.bank,
    Eq.refl z.difference,Eq.refl z.p,Eq.refl (receive v.out z.onDay v.split),Eq.refl v.before,
    Eq.refl v.after,Eq.refl z.cut,Eq.refl z.day,Eq.refl v.amount,Eq.refl z.terms⟩

end Obligations.Audit.BookFill.Intake
