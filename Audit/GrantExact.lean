import Audit.StageContainment
import Audit.JournalExact

namespace Obligations.Audit.GrantExact
open AssignedExecution AssignedCoverage AssignedSlices Discharge
open ClaimTransfer (GrantedPart)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)
variable (g : GrantedPart) (d : Duty String P)
variable (snap : a.history.price.snapshot a.cut = .ok (some g,d))

theorem positive (x : Setoff.Match) (m : x ∈ o.ledger.entries) : 0 < x.units := by
  have valid := (AssignedExecution.exact a o date).mpr run
  have nonempty : o.ledger.entries ≠ [] := by intro eq; rw [eq] at m; contradiction
  obtain ⟨e,rest,_⟩ := valid.2
  obtain ⟨n,xs,_,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid nonempty e rest
  have all : ∀ s ∈ xs, s.notice = n ∧ a.cut.before s.effective = false ∧ s.decision = a.cut := by
    intro s h
    obtain ⟨sn,_,_,_,_,_,dec,time⟩ := facts s h
    exact ⟨sn,time,dec⟩
  have trace := StageLinks.replay n a.cut xs _ _ all replayed
  exact StageContainment.positive n a.cut trace x (MoveDates.reverseMember (by simpa using m))

theorem limits (x : Setoff.Match) (m : x ∈ o.ledger.entries) :
    g.part.lo ≤ x.passivePart.lo ∧ x.passivePart.hi ≤ g.part.hi := by
  obtain ⟨cut,grant,e,delivery,saved,withinPart⟩ :=
    AssignedSetoff.assessed_grant a.history.price a.history.other a.history.basis a.history.notice
      a.reading.1 a.history.awareness a.reading.2 o run
  cases Option.some.inj (date.1.symm.trans delivery)
  rw [snap] at saved
  cases Except.ok.inj saved
  rcases withinPart with empty | ⟨actual,n,p,eq,part,bounds,posted⟩
  · rw [empty] at m; contradiction
  cases Option.some.inj eq
  apply StageContainment.limits g.part x (positive a o date run x m)
  intro u h
  exact bounds u (StageContainment.included n a.cut p _ _ _ part posted x m u h)

theorem confined : AssignedPortions.confined o g = true := by
  apply List.all_eq_true.mpr
  intro p h
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  have le := limits a o date run g d snap x (List.mem_filter.mp m).1
  simp [le.1,le.2]

theorem balance (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : slice a o 0 g.part.lo = .ok pre) (sold : slice a o g.part.lo g.part.hi = .ok buyer)
    (own : slice a o g.part.hi (face a) = .ok seller) :
    pre = 0 ∧ buyer = o.holderRemaining ∧ seller = o.retained ∧ n = buyer + seller := by
  have valid := (AssignedExecution.exact a o date).mpr run
  have inside := confined a o date run g d snap
  have check := JournalExact.verified a o date valid d ⟨_,snap⟩
  obtain ⟨zero,kept,rest,_⟩ := JournalAudit.decideParts a o d date valid g snap inside true check
    n pre buyer seller full early sold own
  have total := JournalExact.balance a o date run n full
  have eq := rest.mp rfl
  exact ⟨zero,eq,kept,by omega⟩

end Obligations.Audit.GrantExact
