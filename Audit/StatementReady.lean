import Audit.HistoryCertain
import Audit.CoveredStatement

namespace Obligations.Audit.StatementReady
open AssignedExecution AssignedCoverage AssignedSlices Discharge
open ClaimTransfer (GrantedPart)
open Surety (Moment)
open Subsidiary (Portion)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)
variable (c : Delay.Case String P) (hist : history a o = .ok c)
variable (checks : EndChecks.Checks c a.cut)

theorem remaining (g : Option GrantedPart) (d : Duty String P)
    (snap : a.history.price.snapshot a.cut = .ok (g,d))
    (p : Portion) (lo : p.lo ≤ p.hi) (hi : p.hi ≤ face a) (extent : Extent)
    (rangeOk : d.range extent = .ok p) :
    ∃ n, o.ledger.remaining (target a) a.cut extent = .ok n := by
  have valid := (AssignedExecution.exact a o date).mpr run
  have found := JournalExact.find a o date valid d ⟨_,snap⟩
  have frame := (o.ledger.book.history_preserves_facts _ _ _ _ _ found hist).2
  obtain ⟨_,line⟩ := a.history.price.snapshot_line _ _ _ snap
  have plain : c.interruptions = [] ∧ c.barriers = [] ∧ c.schedule.paid = [] := by
    rw [frame,line]; exact ⟨rfl,rfl,rfl⟩
  have size : c.schedule.units = face a := by rw [frame,line]; rfl
  have stamp : c.schedule.completeThrough = a.cut := by rw [frame]
  have certain := HistoryCertain.certain a o date run c hist checks
  obtain ⟨v,pos⟩ := EndChecks.available c a.cut checks certain plain stamp p lo (by rw [size]; exact hi)
  obtain ⟨_,_,fr,_⟩ := valid.2
  unfold history at hist
  rw [date.2] at hist
  simp [Setoff.Result.remaining,fr.1,date.2,Book.remaining,found,hist,rangeOk,pos,bind,Except.bind,pure,Except.pure]

theorem available : ∃ s, AssignedSlices.read a o = .ok s := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,⟨g,snap⟩,_⟩ := valid.2
  let p := range a g
  have bounds : p.lo ≤ p.hi ∧ p.hi ≤ face a := by
    cases g with
    | none => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
    | some x =>
      obtain ⟨grant,xs,obs,_⟩ := a.history.price.snapshot_trace _ _ _ snap
      exact ⟨(ChainBalance.bounds _ _ _ grant _ obs).2.1,ChainGrant.nominal _ _ _ grant⟩
  obtain ⟨lo,hi⟩ := bounds
  obtain ⟨_,line⟩ := a.history.price.snapshot_line _ _ _ snap
  have div : d.divisible = true := by rw [line]; rfl
  have size : d.case.whole.hi = face a := by rw [line]; rfl
  have whole : d.case.whole = ⟨0,face a⟩ := by rw [line]; rfl
  have partOk (l r : Nat) (lr : l ≤ r) (cap : r ≤ face a) : ∃ n, slice a o l r = .ok n :=
    remaining a o date run c hist checks g d snap ⟨l,r⟩ lr cap (.part ⟨l,r⟩)
      (by simp [Duty.range,div,size,Nat.not_lt_of_le lr,Nat.not_lt_of_le cap])
  obtain ⟨n,t⟩ := remaining a o date run c hist checks g d snap ⟨0,face a⟩ (Nat.zero_le _) (Nat.le_refl _)
    .whole (by simp [Duty.range,whole])
  change priceRead a o = .ok n at t
  obtain ⟨_,u⟩ := partOk 0 p.lo (Nat.zero_le _) (Nat.le_trans lo hi)
  obtain ⟨_,v⟩ := partOk p.lo p.hi lo hi
  obtain ⟨_,w⟩ := partOk p.hi (face a) hi (Nat.le_refl _)
  simp [AssignedSlices.read,snap,t,u,v,w,bind,Except.bind,Except.mapError,pure,Except.pure]

theorem active (used : o.ledger.entries ≠ []) : ∃ s, AssignedSlices.read a o = .ok s := by
  obtain ⟨w,p,v,h,pos⟩ := HistoryAvailable.active a o date run used
  exact available a o date run w (by unfold history; rw [date.2,h]) (EndChecks.checks _ _ _ _ pos)

theorem necessary (n : Nat) (full : priceRead a o = .ok n) : EndChecks.Checks c a.cut := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨_,_,fr,_⟩ := valid.2
  unfold priceRead Setoff.Result.remaining at full
  rw [fr.1] at full
  obtain ⟨_,w,v,_,h,pos,_⟩ := BookCoverage.read _ _ _ _ _ full
  unfold history at hist
  cases Except.ok.inj (h.symm.trans hist)
  rw [date.2] at pos
  exact EndChecks.checks _ _ _ _ pos

theorem iffChecked : (∃ s, AssignedSlices.read a o = .ok s) ↔ EndChecks.Checks c a.cut := by
  constructor
  · rintro ⟨s,h⟩
    have valid := (AssignedExecution.exact a o date).mpr run
    have full := (AssignedSlices.statement a o date valid s h).2.1
    exact necessary a o date run c hist _ full
  exact available a o date run c hist

theorem iffPrice : (∃ s, AssignedSlices.read a o = .ok s) ↔ ∃ n, priceRead a o = .ok n := by
  have valid := (AssignedExecution.exact a o date).mpr run
  constructor
  · rintro ⟨s,h⟩
    exact ⟨_,(AssignedSlices.statement a o date valid s h).2.1⟩
  rintro ⟨n,h⟩
  obtain ⟨w,r⟩ := HistoryAvailable.existsHistory a o date run
  exact (iffChecked a o date run w r).mpr (necessary a o date run w r n h)

theorem iffSnapshot (empty : o.ledger.entries = []) (d : Duty String P) (snap : restored a d) :
    (∃ s, AssignedSlices.read a o = .ok s) ↔ EndChecks.Checks d.case a.cut :=
  iffChecked a o date run d.case (HistoryAvailable.idle a o date run empty d snap)

end Obligations.Audit.StatementReady
