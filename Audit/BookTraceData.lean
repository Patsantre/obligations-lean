import Audit.BookVersionsContextAll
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


structure Data where
  result : Result String Party
  checks : LocalChecks z
  input : verified z result
  bounds : within z = true
  path : DebtPath Party
  fromFile : raw path = z.path
  accepted : PathOK path
  report : IndependentGuarantee.Examination.Report String Party
  pause : IndependentGuarantee.GuaranteeResponse.Suspension String
  event : resumed z.bank.ledger report pause

theorem data_exact : Nonempty (Data z) ↔ LocalChecks z ∧ passes z = true := by
  constructor
  · rintro ⟨d⟩
    exact ⟨d.checks,(passes_exact _).mpr ⟨_,d.input,d.bounds⟩⟩
  rintro ⟨localOK,ok⟩
  obtain ⟨v,input,b⟩ := (passes_exact _).mp ok
  have original := input
  obtain ⟨_,_,_,_,_,_,_,_,⟨path,fromFile,pathOK⟩,_⟩ := input
  obtain ⟨ex,pause,h⟩ := resume_from_bank z.bank
  exact ⟨⟨v,localOK,original,b,path,fromFile,pathOK,ex,pause,h⟩⟩

theorem deterministic (a b : Data z) : a = b := by
  have result := Option.some.inj (((compute_exact ..).mpr a.input.1).symm.trans
    ((compute_exact ..).mpr b.input.1))
  have path := route_unique a.path b.path (a.fromFile.trans b.fromFile.symm) a.accepted b.accepted
  have ev := Option.some.inj (Except.ok.inj (a.event.symm.trans b.event))
  cases a
  cases b
  simp only at result path ev
  cases result
  cases path
  cases ev
  rfl

end OriginTrace
end Obligations.Audit.BookFill.Intake
