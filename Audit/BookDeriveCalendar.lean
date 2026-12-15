import Audit.BookDeriveTender
namespace Obligations.Audit.BookDerive
open Consistency Composition Paragraphs ParagraphFields RegistryIdentity BookReadings
open IndependentGuarantee.BeneficiaryLiability
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open BookEnumerate

open PerformanceTerm
def periodWindow (cal : Calendar) (p : DatedPaymentConsistency.Period) :
    {w // cal.validDaysAfterDate p.date p.count w} := by
  have bound := cal.firstOpenAtOrAfter (p.date+p.count)
  exact ⟨⟨p.date+1,_,Nat.le_trans (Nat.add_le_add_left p.positive _) bound.1⟩,rfl,bound⟩

def dated : Recipe ⟨.performance,7⟩ := by
  intro _ a
  let c := a.history
  let u := periodWindow c.calendar c.first
  let v := periodWindow c.calendar c.second
  let h : PaymentConsistency.History := ⟨c.balances,c.paid,
    PaymentAllocation.datedOrder u.val.last v.val.last c.firstSecurity c.secondSecurity a.cut.day c.direction⟩
  let t : Assessment PaymentConsistency.History Unit := ⟨h,a.cut,a.knownThrough,()⟩
  refine ⟨(distribution PUnit.unit t).val,fun valid => ?_⟩
  obtain ⟨x,e,w⟩ := (distribution PUnit.unit t).property ⟨valid.1,valid.2 _ _ u.property v.property⟩
  refine ⟨x,e,⟨_,_,u.property,v.property,w.1⟩,?_⟩
  rintro rule side n ⟨d,f,hu,hv,result⟩
  have hd := daysAfterDate_compatible c.calendar c.first.date c.first.count d u.val hu u.property
  have hf := daysAfterDate_compatible c.calendar c.second.date c.second.count f v.val hv v.property
  subst d
  subst f
  exact w.2 rule side n result

def late (s : Schedule) (day : Nat) : Decidable (∃ w, s = .determined w ∧ w.last < day) := by
  cases s <;> simp <;> infer_instance

def facultative : Method ⟨.notion,4⟩ := by
  rintro ⟨A,_⟩ a
  let h := a.history
  letI := late (h.due.schedule h.calendar a.cut.day) a.cut.day
  refine ⟨some (if ∃ w, h.due.schedule h.calendar a.cut.day = .determined w ∧ w.last < a.cut.day
    then some h.terms.main else none),?_⟩
  intro y w
  apply congrArg some
  split <;> rename_i d <;> rcases w.1 with ⟨p,e⟩|⟨p,e⟩
  · exact e
  · exact (p d).elim
  · exact (d p).elim
  · exact e

end Obligations.Audit.BookDerive
