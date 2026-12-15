import Audit.TraceSupport
import Audit.AssignedStages

namespace Obligations.Audit.JournalTotal
open AssignedExecution AssignedCoverage JournalAudit Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)

theorem separated (counter : Duty String P)
    (found : a.history.other.findDuty a.history.notice.active.target = .ok counter) :
    a.history.notice.active.target ≠ target a := by
  intro eq
  have empty : a.history.other.duties.filter (·.target == target a) = [] :=
    Untouched.filtered _ _ (fun d m => (beq_eq_false_iff_ne ..).mpr ((AssignedIsolation.separate a o date valid).1 d m))
  simp [Book.findDuty,eq,empty,throw,MonadExceptOf.throw] at found

private theorem fromTargets (passive : a.history.notice.passive.target = target a)
    (other : o.ledger.entries = [] ∨ ∃ d, a.history.other.findDuty a.history.notice.active.target = .ok d) :
    supported a o = true := by
  by_cases empty : o.ledger.entries = []
  · obtain ⟨d,_⟩ := valid.2
    exact ((read a o d true).mp (JournalAudit.idle a o d date valid empty)).1
  obtain ⟨counter,found⟩ := other.resolve_left empty
  have diff := separated a o date valid counter found
  have run := (AssignedExecution.exact a o date).mp valid
  obtain ⟨_,_,_,_,same,_⟩ := AssignedSetoff.assessed_on a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  obtain ⟨d,snap,_⟩ := valid.2
  obtain ⟨n,xs,choice,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid empty d snap
  obtain ⟨id,_,_,_,act,pas,_⟩ := same_notice _ _ choice
  have snd := pas.trans passive
  have all : ∀ s ∈ xs, s.notice = n ∧ a.cut.before s.effective = false ∧ s.decision = a.cut := by
    intro s m
    obtain ⟨sn,_,_,_,_,_,dec,time⟩ := facts s m
    exact ⟨sn,time,dec⟩
  have trace := StageLinks.replay n a.cut xs _ _ all replayed
  refine TraceSupport.supported n a o trace date.2 (by rw [same,id]) snd.symm ?_ ?_
  · intro r m
    rw [snd]
    exact (AssignedIsolation.separate a o date valid).2.1 r (List.mem_filter.mp m).1
  rw [act,snd]
  exact diff

theorem support : supported a o = true := by
  have run := (AssignedExecution.exact a o date).mp valid
  have cert := AssignedSetoff.assessed_targets a.history.price a.history.other a.history.basis
    a.history.notice a.reading.1 a.history.awareness a.reading.2 o run
  exact fromTargets a o date valid cert.1 cert.2

theorem total (d : Duty String P) : verdict a o d = some (fresh a o d) :=
  (JournalAudit.read ..).mpr ⟨support a o date valid,rfl⟩

theorem balance (d : Duty String P) (snap : restored a d)
    (n : Nat) (full : priceRead a o = .ok n) :
    (fresh a o d = true ↔ n = o.retained + o.holderRemaining) ∧
    (fresh a o d = false ↔ o.retained + o.holderRemaining < n) :=
  decideBalance a o d date valid snap _ (total a o date valid d) n full

theorem discrepancy (d : Duty String P) (snap : restored a d)
    (c : Delay.Case String P) (hist : history a o = .ok c)
    (n : Nat) (full : priceRead a o = .ok n) :
    let r := AssignedDelta.report a o d c
    n = o.retained + o.holderRemaining + r.repeats + r.alreadyClosed := by
  obtain ⟨listed,verified⟩ := (Bool.and_eq_true ..).mp (support a o date valid)
  exact (AssignedOrigin.exact a o date valid d c snap hist listed verified n full).1

theorem parts (g : ClaimTransfer.GrantedPart) (d : Duty String P)
    (someGrant : a.history.price.snapshot a.cut = .ok (some g,d))
    (inside : AssignedPortions.confined o g = true)
    (n pre buyer seller : Nat) (full : priceRead a o = .ok n)
    (early : AssignedSlices.slice a o 0 g.part.lo = .ok pre)
    (sold : AssignedSlices.slice a o g.part.lo g.part.hi = .ok buyer)
    (own : AssignedSlices.slice a o g.part.hi (face a) = .ok seller) :
    pre = 0 ∧ seller = o.retained ∧ (fresh a o d = true ↔ buyer = o.holderRemaining) ∧
      (fresh a o d = false ↔ o.holderRemaining < buyer) :=
  decideParts a o d date valid g someGrant inside _ (total a o date valid d)
    n pre buyer seller full early sold own

/-- Из результата расчёта извлекаются исходная обязанность и общий исход.
Согласование книги с журналом не предполагается во входных данных. -/
theorem successful (run : AssignedBar.produced a o)
    (n : Nat) (full : priceRead a o = .ok n) :
    ∃ d, restored a d ∧ verdict a o d = some (fresh a o d) ∧
      (fresh a o d = true ↔ n = o.retained + o.holderRemaining) ∧
      (fresh a o d = false ↔ o.retained + o.holderRemaining < n) := by
  have common := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,snap,_⟩ := common.2
  exact ⟨d,snap,total a o date common d,balance a o date common d snap n full⟩

end Obligations.Audit.JournalTotal
