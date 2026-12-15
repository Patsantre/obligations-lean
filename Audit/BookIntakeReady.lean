import Audit.BookIntakeDelay
namespace Obligations.Audit.BookFill.Intake
open Consistency Composition Paragraphs ParagraphSources RegistryIdentity BookReadings BookChronology
open BookSuretyPayment
open Surety (Moment ConsecutivePayments PostedPayments)
variable {Id Party : Type} [DecidableEq Id] [DecidableEq Party]


open AlternativePerformanceConsistency

def available (h : AlternativePerformanceConsistency.History Party) (cut seen : Moment) :=
  let e := h.event
  let a := h.ban
  decide (seen.before cut = false ∧ cut.before e.when = false ∧ e.occurred.atTime seen = some true ∧
    a.target = e.target ∧ a.extent = e.extent ∧ a.starts = e.when ∧ a.starts.before a.issued = false ∧
    a.legalAlternative = e.means.throughOthers ∧ a.legalAlternative.atTime seen = some true) &&
  accepts (h.book.findDuty e.target) fun d =>
  accepts (d.range e.extent) fun p =>
  d.case.schedule.opens.before e.when &&
  accepts (h.book.history e.target e.when seen) fun hist =>
  accepts (hist.openParts p e.when seen (includeRestorable := true)) fun parts =>
  decide ((hist.openParts p e.when seen .beforeEvent (includeRestorable := true)).toOption = some parts ∧
    parts.isEmpty = false)

theorem available_exact (a : Assessment (AlternativePerformanceConsistency.History Party) Unit) :
    available a.history a.cut a.knownThrough = true ↔
      (AlternativePerformanceConsistency.model Party).admissible a := by
  simp only [available,Bool.and_eq_true,decide_eq_true_iff,accepts_iff,ok_option,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,x,hx,y,hy,u,w,hw,z,hz,t,l⟩
    exact ⟨a,b,c,d,e,f,g,h,i,x,w,y,z,hx,hy,u,hw,hz,t,l⟩
  rintro ⟨a,b,c,d,e,f,g,h,i,x,w,y,z,hx,hy,u,hw,hz,t,l⟩
  exact ⟨a,b,c,d,e,f,g,h,i,x,hx,y,hy,u,w,hw,z,hz,t,l⟩

end Obligations.Audit.BookFill.Intake
