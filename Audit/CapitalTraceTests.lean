import Audit.CapitalTrace
import Audit.ReturnTests

namespace Obligations.Audit.CapitalTraceTests
open IndependentGuarantee Variation PacketCoverTests PacketExposureTests ReturnTests

def result (consent own : Bool) (m : Recourse String String) :=
  if own then (source consent).recovery m seen else (source consent).performanceRecovery m seen

theorem duplicate (consent own : Bool) :
    result consent own returned = .ok (trace consent).result := by
  cases consent <;> cases own <;> rfl

example (consent own : Bool) :
    ∃ ps, ReturnRegister.Legal (trace consent).result.outlays (trace consent).credits ps := by
  obtain ⟨_,_,_,_,_,_,ps,h,_⟩ :=
    CapitalTrace.joint _ _ _ _ _ (show
      (if own then (source consent).recovery returned seen
       else (source consent).performanceRecovery returned seen) = .ok (trace consent).result
       from duplicate consent own)
  exact ⟨ps,h⟩

def legacy (t : Moment) (n : Nat) := {mandate with repaid := [(t,n)]}

example (own consent : Bool) :
    result consent own (legacy ⟨24,5⟩ 1) = .error .repaymentAllocation := by
  cases consent <;> cases own <;> rfl

example (own : Bool) :
    result false own (legacy paid 100001) = .error .repaymentAllocation := by
  cases own <;> rfl

example (own : Bool) :
    (result true own (legacy paid 100001)).map Recovery.repaid = .ok 100001 := by
  cases own <;> rfl

example (own : Bool) :
    result true own {returned with repaid := [(⟨25,2⟩,30000)]} = .error .repaymentRecord := by
  cases own <;> rfl

example : creditedCapital lines.reverse book = .ok 10 := by rfl
example : creditedCapital lines.reverse [early,later] = .ok 10 := by rfl
example : creditedCapital lines.reverse [{early with amount := 6},later] =
    .error .repaymentAllocation := by rfl

/-- Без предпосылки о порядке выплат обратная импликация ложна. -/
theorem order_matters :
    let cs := [early,{early with atTime := ⟨1,0⟩}]
    (∃ ps, ReturnRegister.Legal lines cs ps) ∧
    creditedCapital lines cs = .error .repaymentAllocation ∧
    creditedCapital lines.reverse cs = .ok 10 := by
  intro cs
  exact ⟨(ReturnRegister.review_iff ..).mp (by decide),rfl,rfl⟩

open ReturnRegister ReturnCapacity DatedObservations

def extra : List (RecoveryLine Bool) := lines ++ [⟨later.atTime,true,5,5⟩]
def competing := [{early with amount := 6},later]

def separate (t : Moment) :=
  decide (direct competing t false ≤ gross extra t false) &&
  decide (direct competing t true ≤ gross extra t true) &&
  decide (amount (free competing) t + direct competing t false + direct competing t true ≤
    gross extra t false + gross extra t true)

/-- Обычная сверка на каждой дате не обнаруживает конкуренцию за ранние выплаты. -/
theorem hidden_conflict :
    (∀ t, separate t = true) ∧
    (¬ ∃ ps, Legal extra competing ps) ∧
    creditedCapital extra.reverse competing = .error .repaymentAllocation := by
  refine ⟨?_,fun h => ?_,rfl⟩
  · intro t
    obtain ⟨s,m,_,eq⟩ := representative (dates extra competing) t
    obtain ⟨g,d,a⟩ := stable extra competing s t eq
    have test : (origin :: dates extra competing).all separate = true := by decide
    have ok := List.all_eq_true.mp test s m
    unfold separate at ok
    rwa [g,d,a] at ok
  · have fit := (CapitalReview.fits_iff ..).mpr h
    let u := fun k : Bool => if k then early.atTime else later.atTime
    have bad : 11 ≤ 10 := fit.2 early.atTime u (by intro k; cases k <;> decide)
    omega

end Obligations.Audit.CapitalTraceTests
