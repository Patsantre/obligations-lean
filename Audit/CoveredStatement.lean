import Audit.HistoryAvailable
import Audit.StatementExact

namespace Obligations.Audit.CoveredStatement
open AssignedExecution AssignedCoverage AssignedSlices ConfirmedCoverage CoverageMultiplicity
open Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)
variable (c : Delay.Case String P) (hist : history a o = .ok c)

theorem total : rest 0 (face a) (closed c a.cut a.knownThrough) = o.retained + o.holderRemaining := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,snap,_⟩ := valid.2
  obtain ⟨listed,verified⟩ := (Bool.and_eq_true ..).mp (JournalTotal.support a o date valid)
  have no := AssignedOrigin.noExtra a o date valid d c snap hist listed
  have loss := AssignedDelta.recorded a o d c date valid snap hist verified
  have fresh := JournalExact.clean a o date valid d snap
  obtain ⟨repeats,overlap⟩ := (JournalAudit.fresh_iff a o d c).mp fresh
  have gain := AssignedDelta.balance a o d c
  rw [loss,repeats,overlap,no,Nat.zero_add,Nat.add_zero,Nat.add_zero] at gain
  have found := JournalExact.find a o date valid d snap
  have keep := BookGrowth.preserve _ _ _ _ _ _ found hist
  have sub : ∀ p ∈ closed d.case a.cut a.cut, p ∈ closed c a.cut a.knownThrough := by
    rw [date.2] at keep ⊢
    exact keep
  have inc := BookGrowth.count (face a) _ _ sub
  unfold AssignedGrowth.gain at gain
  rw [gain,AssignedGrowth.baseline a o date valid d snap] at inc
  obtain ⟨_,_,_,sum⟩ := account a o date valid
  unfold rest
  rw [Nat.sub_zero]
  change face a - net (face a) _ = _
  omega

def calculate (g : Option ClaimTransfer.GrantedPart) : Statement :=
  let p := range a g
  let xs := closed c a.cut a.knownThrough
  ⟨p,rest 0 (face a) xs,rest 0 p.lo xs,rest p.lo p.hi xs,rest p.hi (face a) xs⟩

def exact (s : Statement) :=
  s.before = 0 ∧ s.holder = o.holderRemaining ∧ s.retained = o.retained ∧
  s.total = s.holder + s.retained

theorem parts (g : Option ClaimTransfer.GrantedPart) (d : Duty String P)
    (snap : a.history.price.snapshot a.cut = .ok (g,d)) : exact o (calculate a c g) := by
  have sum := total a o date run c hist
  cases g with
  | none =>
    have zero := (StatementExact.noGrant a o date run d snap).2
    have empty (l : Nat) : rest l l (closed c a.cut a.knownThrough) = 0 := by simp [rest]
    simp [exact,calculate,range,empty,sum,zero]
  | some g =>
    have valid := (AssignedExecution.exact a o date).mpr run
    have found := JournalExact.find a o date valid d ⟨_,snap⟩
    have keep := BookGrowth.preserve _ _ _ _ _ _ found hist
    have sub : ∀ p ∈ closed d.case a.cut a.cut, p ∈ closed c a.cut a.knownThrough := by
      rw [date.2] at keep ⊢
      exact keep
    have listed := ((Bool.and_eq_true ..).mp (JournalTotal.support a o date valid)).1
    have stable := AssignedPortions.sellerStable a o date valid g d snap c hist listed
      (GrantExact.confined a o date run g d snap)
    unfold SliceDelta.gain at stable
    obtain ⟨first,_,last⟩ := SliceDelta.base a o date valid g d snap
    have early := SliceDelta.shrink 0 g.part.lo _ _ sub
    have late := SliceDelta.shrink g.part.hi (face a) _ _ sub
    rw [first] at early
    rw [last,stable,Nat.add_zero] at late
    obtain ⟨grant,xs,obs,_⟩ := a.history.price.snapshot_trace a.cut _ d snap
    have hi : g.part.hi ≤ face a := ChainGrant.nominal _ _ _ grant
    have lo := (ChainBalance.bounds _ _ _ grant xs obs).2.1
    have splitSum := sum
    rw [split 0 g.part.hi _ _ (Nat.zero_le _) hi,split 0 g.part.lo _ _ (Nat.zero_le _) lo] at splitSum
    simp only [exact,calculate,range]
    exact ⟨by omega,by omega,late,by omega⟩

/-- Ведомость по подтверждённым участкам. Расчёт следует исходной
истории цены и не подставляет остатки из результата зачёта. -/
noncomputable def report : Option Statement := do
  let (g,_) ← (a.history.price.snapshot a.cut).toOption
  let w ← (history a o).toOption
  return calculate a w g

theorem available : ∃ s, report a o = some s ∧ exact o s := by
  obtain ⟨w,h⟩ := HistoryAvailable.existsHistory a o date run
  obtain ⟨d,⟨g,snap⟩,_⟩ := ((AssignedExecution.exact a o date).mpr run).2
  exact ⟨calculate a w g,by simp [report,h,snap,Except.toOption],parts a o date run w h g d snap⟩

theorem agrees (s : Statement) (ok : AssignedSlices.read a o = .ok s) :
    report a o = some s := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨⟨g,d,snap,part⟩,_,_⟩ := AssignedSlices.statement a o date valid s ok
  obtain ⟨w,h⟩ := HistoryAvailable.existsHistory a o date run
  have one := parts a o date run w h g d snap
  have two := StatementExact.statement a o date run s ok
  have eq : calculate a w g = s := by
    have same : (calculate a w g).range = s.range := part.symm
    generalize calculate a w g = z at *
    cases s
    cases z
    simp only [exact] at one
    simp at same two ⊢
    exact ⟨same,by omega,by omega,by omega,by omega⟩
  simp [report,h,snap,Except.toOption,eq]

end Obligations.Audit.CoveredStatement
