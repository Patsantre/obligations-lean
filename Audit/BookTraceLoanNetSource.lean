import Audit.BookTraceLoanNetAssessment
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


namespace Capital
open Surety.Deadline Surety.Lifecycle

namespace Net
open Surety Linked
variable (f : Desk.Form Party Bank) (c : Contract) (r : Timing.Reading)

def conditions (x : Replay.Record Party) (m : Moment) (cap : Nat) :=
  x.loan.endEvent = .debtorLiquidated m ∧ m.day ≤ x.date ∧
  checkLoan x.loan = .ok () ∧
  (x.loan.succession.atDay x.loan.originalDebtor x.date).standing = .continues ∧
  partsAgree x.loan x.date m x.loan.tranches ∧
  assessed x.loan x.date x.demand cap (lowerTotal x.loan x.date m x.loan.tranches) ∧
  assessed x.loan x.date x.demand cap (upperTotal x.loan x.date m x.loan.tranches)

def supported :=
  Timing.supported f c = true ∧
  ∃ (o : Report Party) (x : Replay.Record Party) (u : Request) (m : Moment),
    extract f (Timing.project r c) = .ok o ∧
    Replay.capture (Timing.project r c) f = some x ∧
    extractRequest f [] = some u ∧ conditions x m (ceiling x)

theorem row_of_source (h : supported f c r) :
    checkRow (read f c r) = true := by
  obtain ⟨raw,o,⟨l,day,d⟩,u,m,ok,recEq,orig,cut,active,validLoan,standing,parts,a,b⟩ := h
  simp only at cut active validLoan standing parts a b
  let cap := ceiling (Replay.Record.mk l day d)
  let q := request l day m l.tranches cap
  have act : ask f (Timing.project r c) = some q := by
    simp only [ask,recEq,orig,bind,Option.bind,make,cut,active,if_true]
  have rawEq := Replay.captured _ _ _ ok
  rw [recEq] at rawEq
  have eq := Except.ok.inj ((evaluate_exact l day m d cap validLoan standing parts a b).symm.trans rawEq)
  apply (checkRow_exact ..).mpr
  refine ⟨⟨q,o.result⟩,⟨raw,⟨o,ok,rfl⟩,act⟩,?_⟩
  have ord := ordered_total m day l l.tranches
  obtain ⟨le,hi⟩ := limits l day m l.tranches cap active
  simp only [faithful,q,← eq,le,hi]
  have leCap : min cap (lowerTotal l day m l.tranches) ≤ min cap (upperTotal l day m l.tranches) := by omega
  simp [Nat.add_sub_of_le leCap]

variable {I J : Type} (fs : I → Desk.Form Party Bank) (held : I → Bool)
  (atFile : J → I) (cs : J → Contract) (C : (I → Cash → Nat) → Prop)

theorem from_sources (base : reconstructed fs held sarbash) (money : C (OriginTrace.totals fs))
    (ok : ∀ j, supported (fs (atFile j)) (cs j) r) :
    exactFamily fs held atFile cs r C :=
  (family_exact ..).mpr ⟨base,money,fun j => row_of_source _ _ _ (ok j)⟩
end Net

end Capital
end OriginTrace
end Obligations.Audit.BookFill.Intake
