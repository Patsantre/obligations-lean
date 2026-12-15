import Audit.IdleReconciliation

namespace Obligations.Audit.AssignedOrigin
open AssignedExecution AssignedCoverage AssignedIsolation ConfirmedCoverage JournalDelta
open Discharge
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (valid : shared a o)
variable (d : Duty String P) (c : Delay.Case String P)
variable (snap : restored a d) (hist : history a o = .ok c)

theorem origin (e : Delay.EndOfPerformance String P) (mem : e ∈ c.ends) :
    e ∈ d.case.ends ∨ ∃ r ∈ o.ledger.book.records, r.target = target a ∧
      e.id = r.id ∧ e.when = r.when ∧ r.extent = .part e.part ∧ e.reason = .otherDischarge ∧
      ∃ x ∈ o.ledger.entries, leg r x := by
  let k := target a
  let b := o.ledger.book
  let rows := (b.records.filter (fun row => row.target == k && !a.cut.before row.when)).eraseDups
  have selected (r) (m : r ∈ rows) : r ∈ b.records ∧ r.target = k := by
    obtain ⟨n,h⟩ := List.mem_filter.mp ((PublicActRegister.erase_members ..).mp m)
    simp at h
    exact ⟨n,h.1⟩
  have onlySetoff (r) (m : r ∈ rows) : ∃ id, r.ground = .setoff id := by
    obtain ⟨n,h⟩ := selected r m
    obtain ⟨x,_,e⟩ := priceRows a o date valid r n h
    exact ⟨x.declaration,e.1⟩
  have legs (p : Pact String P) (m : p ∈ (b.pacts.filter (fun p => !a.cut.before p.effective)).eraseDups) :
      p.legs.eraseDups.filter (·.target == k) = [] := by
    have n := (List.mem_filter.mp ((PublicActRegister.erase_members ..).mp m)).1
    exact Untouched.filtered _ _ (fun l h => (beq_eq_false_iff_ne ..).mpr
      (noPacts a o date valid p n l ((PublicActRegister.erase_members ..).mp h)))
  have found := AssignedDelta.duty a o d c date valid snap hist
  rcases b.setoff_origin k a.cut a.knownThrough d c found hist onlySetoff legs e mem with
    old | ⟨r,m,id,time,range,reason⟩
  · exact .inl old
  obtain ⟨n,h⟩ := selected r m
  obtain ⟨x,u,link⟩ := priceRows a o date valid r n h
  refine .inr ⟨r,n,h,id,time,?_,reason,x,u,link⟩
  have part (p) (eq : r.extent = .part p) : r.extent = .part e.part := by
    rw [eq] at range
    simp only [Duty.range] at range
    split at range
    · contradiction
    rw [← Except.ok.inj range,eq]
  rcases link.2.2.2 with left | right
  · exact part _ left
  exact part _ right.1

def listed :=
  (o.ledger.book.records.filter (fun r => r.target == target a && !a.cut.before r.when)).all
    (fun r => (AssignedDelta.entries o).any (fun p => r.extent == .part p))

theorem outside (positive : 0 < (AssignedDelta.report a o d c).outsideJournal) :
    ∃ r ∈ o.ledger.book.records, r.target = target a ∧ a.cut.before r.when = false ∧
      (∃ x ∈ o.ledger.entries, leg r x) ∧
      ∃ p, r.extent = .part p ∧ p ∉ AssignedDelta.entries o ∧
        ∃ u, u < face a ∧ p.has u = true ∧ hit (closed d.case a.cut a.cut) u = false ∧
          hit (AssignedDelta.entries o) u = false := by
  obtain ⟨e,m,active,u,lt,inside,oldNo,entryNo⟩ :=
    (JournalRecords.unexplained a.cut a.knownThrough c (face a) (closed d.case a.cut a.cut)
      (AssignedDelta.entries o)).mp positive
  rcases origin a o date valid d c snap hist e m with old | ⟨r,n,h,_,time,part,_,link⟩
  · have found := AssignedDelta.duty a o d c date valid snap hist
    have frame := (o.ledger.book.history_preserves_facts _ _ _ _ _ found hist).2
    have ref : e.ref = d.case.schedule.ref := by
      have eq := active.1
      rw [frame] at eq
      exact eq
    have yes := active.2.2
    rw [date.2] at yes
    have prior : e.part ∈ closed d.case a.cut a.cut :=
      (member ..).mpr ⟨e,old,⟨ref,active.2.1,yes⟩,rfl⟩
    have bad : hit (closed d.case a.cut a.cut) u = true := List.any_eq_true.mpr ⟨_,prior,inside⟩
    rw [bad] at oldNo
    contradiction
  refine ⟨r,n,h,?_,link,e.part,part,?_,u,lt,inside,oldNo,entryNo⟩
  · simpa [Delay.Side.reached,time] using active.2.1
  intro mem
  have bad : hit (AssignedDelta.entries o) u = true := List.any_eq_true.mpr ⟨_,mem,inside⟩
  rw [bad] at entryNo
  contradiction

theorem noExtra (ok : listed a o = true) : (AssignedDelta.report a o d c).outsideJournal = 0 := by
  cases h : (AssignedDelta.report a o d c).outsideJournal with
  | zero => rfl
  | succ n =>
    obtain ⟨r,m,k,lt,_,p,extent,missing,_⟩ := outside a o date valid d c snap hist (by omega)
    have yes := List.all_eq_true.mp ok r (List.mem_filter.mpr ⟨m,by simp [k,lt]⟩)
    obtain ⟨q,mem,eq⟩ := List.any_eq_true.mp yes
    simp [extent] at eq
    exact False.elim (missing (eq.symm ▸ mem))

theorem exact (ok : listed a o = true) (verified : (AssignedDelta.report a o d c).recordsVerified = true)
    (n : Nat) (read : priceRead a o = .ok n) :
    let r := AssignedDelta.report a o d c
    n = o.retained + o.holderRemaining + r.repeats + r.alreadyClosed ∧
      (n = o.retained + o.holderRemaining ↔ r.repeats = 0 ∧ r.alreadyClosed = 0) := by
  have eq := (AssignedDelta.reconcile a o d c date valid snap hist n read).1
  rw [noExtra a o date valid d c snap hist ok,AssignedDelta.recorded a o d c date valid snap hist verified] at eq
  dsimp only
  exact ⟨by omega,by omega⟩

end Obligations.Audit.AssignedOrigin
