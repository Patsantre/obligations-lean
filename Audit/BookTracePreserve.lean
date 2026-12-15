import Audit.BookTraceFile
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

namespace File
variable {r : Profile} {f : Desk.Form Party Bank} (t : File f r)

theorem matched : Matches t.packet t.data.result t.start := by
  obtain ⟨p,h,read,d⟩ := t
  subst r
  let b := buildAt p d (Events.decideAmount p.q p.wish) (Events.selection p.q d.input.2.1 p.wish).1
  exact ⟨d.input,b.anchor,b.movable,b.court,b.choice,b.bank,b.observed,b.payments,b.posted,
    b.before,b.after,b.cut,b.day,b.amount,b.terms⟩

theorem other : t.start.book.other = t.packet.other := by
  obtain ⟨p,h,read,d⟩ := t
  subst r
  exact (buildAt p d (Events.decideAmount p.q p.wish) (Events.selection p.q d.input.2.1 p.wish).1).other

theorem updated (y : Option Nat) (ok : BookSanctions.allowed t.packet.q y) :
    Preserved t.start (t.atChoice y ok) ∧ (t.atChoice y ok).penalty = y := by
  obtain ⟨p,h,read,d⟩ := t
  subst r
  let a := buildAt p d (Events.decideAmount p.q p.wish) (Events.selection p.q d.input.2.1 p.wish).1
  let b := buildAt p d y ok
  change Preserved a.source b.source ∧ b.source.penalty = y
  have eq := b.court.trans a.court.symm
  refine ⟨⟨eq,?_,b.bank.trans a.bank.symm,b.observed.trans a.observed.symm,
    b.payments.trans a.payments.symm,b.posted.trans a.posted.symm,b.other.trans a.other.symm,
    b.cut.trans a.cut.symm,b.day.trans a.day.symm,b.amount.trans a.amount.symm,b.terms.trans a.terms.symm⟩,
    b.choice⟩
  apply Prod.ext
  · simp only [courtRef,courtKey,eq]
  change courtFacts b.source = courtFacts a.source
  rw [b.anchor,a.anchor,eq]

theorem real (held : Bool) : Desk.summarize f held r = some (row t.packet held) :=
  (Desk.summary_exact _ _ _ _).mpr ⟨_,⟨t.original,_,_,t.matched⟩,rfl⟩

end File
end OriginTrace
end Obligations.Audit.BookFill.Intake
