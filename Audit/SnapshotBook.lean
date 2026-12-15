import Audit.PriorPeak
import Audit.AssignedSlices

namespace Obligations.Audit.SnapshotBook
open ClaimTransfer ConfirmedCoverage PriceMaxima AssignedSlices
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (price : Denominated P I) (cut : Moment)
variable (g : Option GrantedPart) (d : Discharge.Duty String P)

def book : Discharge.Book String P := {duties := [d]}

theorem opening (ok : price.grant cut = .ok g) :
    cut.before price.chain.base.opening = false := by
  unfold Denominated.grant at ok
  obtain ⟨_,h,_⟩ := (FileFlow.bind_ok ..).mp ok
  unfold Series.transfersAt at h
  obtain ⟨_,s,_⟩ := (FileFlow.bind_ok ..).mp h
  unfold Series.lastMoveState at s
  obtain ⟨_,m,_⟩ := (FileFlow.bind_ok ..).mp s
  cases t : cut.before price.chain.base.opening with
  | false => rfl
  | true =>
    simp only [Series.movesThrough,t,Bool.true_or,if_true] at m
    contradiction

theorem plain (ok : price.snapshot cut = .ok (g,d)) : Plain d.case cut ∧
    d.case.schedule.completeThrough = cut ∧ d.case.schedule.units = price.chain.base.claim.quantity := by
  obtain ⟨grant,xs,_,rfl⟩ := price.snapshot_trace cut g d ok
  exact ⟨⟨rfl,rfl,rfl,by simp [Denominated.line,Delay.Side.reached,opening price cut g grant]⟩,rfl,rfl⟩

theorem find : (book d).findDuty d.target = .ok d := by
  simp [book,Discharge.Book.findDuty,List.filter,pure,Except.pure]

theorem history (complete : d.case.schedule.completeThrough = cut) :
    (book d).history d.target cut cut = .ok d.case := by
  subst cut
  have ir : d.case.schedule.completeThrough.before d.case.schedule.completeThrough = false := by
    simp [Moment.before]
  rw [Discharge.Book.history,find]
  simp only [bind,Except.bind,Discharge.Duty.readHistory,Discharge.Duty.readRecordedHistory,ir,Bool.false_eq_true,if_false]
  rfl

theorem balance (ok : price.snapshot cut = .ok (g,d)) (n : Nat)
    (read : (book d).remaining d.target cut cut = .ok n) :
    ∃ xs, price.observations cut g = .ok xs ∧
      n + ChainBalance.amount cut g xs = price.chain.base.claim.quantity := by
  obtain ⟨p,h,size⟩ := plain price cut g d ok
  have bal := BookCoverage.balance (book d) d.target cut cut d d.case n
    (by simp [Moment.before]) p (find d) (history cut d h) read
  obtain ⟨xs,obs,cov⟩ := ChainBalance.snapshot price cut g d ok
  unfold BookCoverage.ended Delay.Case.whole at bal
  rw [size] at bal
  exact ⟨xs,obs,by rw [← cov]; exact bal⟩

end Obligations.Audit.SnapshotBook
