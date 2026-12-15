import Audit.EndChecks
import Audit.HistoryAvailable

namespace Obligations.Audit.HistoryCertain
open AssignedExecution AssignedCoverage Discharge ClaimTransfer
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]

theorem rendered (ref : Damages.Ref String P) (scope : Subsidiary.Portion)
    (xs : List PricePoint) (s : PriceCursor P)
    (e : Delay.EndOfPerformance String P)
    (m : e ∈ (xs.foldl (PriceCursor.advance ref scope) s).ends) :
    e ∈ s.ends ∨ e.established = .decided true e.when := by
  induction xs generalizing s with
  | nil => exact .inl m
  | cons x xs ih =>
    rcases ih _ m with old | yes
    · simp only [PriceCursor.advance] at old
      split at old <;> split at old
      all_goals first | exact .inl old | (rcases List.mem_cons.mp old with rfl | earlier; exact .inr rfl; exact .inl earlier)
    exact .inr yes

theorem posted (n : Setoff.Notice P) (t : Moment)
    {base rows : List (Record String P)} {ms : List Setoff.Match}
    (trace : StageLinks.Trace n t base rows ms) (r : Record String P) (m : r ∈ rows) :
    r ∈ base ∨ r.happened = .decided true t := by
  induction trace with
  | start => exact .inl m
  | add _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl | old
    · exact .inr rfl
    rcases List.mem_cons.mp old with rfl | older
    · exact .inr rfl
    exact ih older

variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)
variable (date : AssignedBar.delivered a) (run : AssignedBar.produced a o)

theorem known (r : Record String P) (m : r ∈ o.ledger.book.records) (hit : r.target = target a) :
    r.happened = .decided true a.cut := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨x,mem,_⟩ := AssignedIsolation.priceRows a o date valid r m hit
  have used : o.ledger.entries ≠ [] := by intro eq; rw [eq] at mem; contradiction
  obtain ⟨d,snap,_⟩ := valid.2
  obtain ⟨n,xs,_,_,_,facts,replayed⟩ := AssignedStages.replay a o date valid used d snap
  have all : ∀ s ∈ xs, s.notice = n ∧ a.cut.before s.effective = false ∧ s.decision = a.cut := by
    intro s h
    obtain ⟨sn,_,_,_,_,_,dec,time⟩ := facts s h
    exact ⟨sn,time,dec⟩
  have trace := StageLinks.replay n a.cut xs _ _ all replayed
  rcases posted n a.cut trace r m with old | yes
  · exact False.elim ((AssignedIsolation.separate a o date valid).2.1 r (List.mem_filter.mp old).1 hit)
  exact yes

theorem certain (c : Delay.Case String P) (hist : history a o = .ok c)
    (checks : EndChecks.Checks c a.cut) : EndChecks.Certain c a.cut := by
  have valid := (AssignedExecution.exact a o date).mpr run
  obtain ⟨d,snap,_⟩ := valid.2
  intro e m ref time
  rcases AssignedOrigin.origin a o date valid d c snap hist e m with old | ⟨r,h,price,id,when,_,_,x,_,leg⟩
  · obtain ⟨g,s⟩ := snap
    obtain ⟨_,xs,_,eq⟩ := a.history.price.snapshot_trace a.cut g d s
    rw [eq] at old
    rcases rendered _ _ xs {} e old with absent | yes
    · contradiction
    simp [Delay.Side.reached] at time
    simp [yes,Statutory.Evidence.atTime,time]
  have found := JournalExact.find a o date valid d snap
  have read : o.ledger.book.history (target a) a.cut a.cut = .ok c := by
    unfold history at hist
    rw [date.2] at hist
    exact hist
  have reached : a.cut.before r.when = false := by simpa [Delay.Side.reached,when] using time
  obtain ⟨_,_,confirmed⟩ := o.ledger.book.history_records_confirmed _ d _ _ c found read r h price reached
  have decided := known a o date run r h price
  obtain ⟨y,mem,yr,yi,yt,_,_,est⟩ := confirmed (by
    simp [leg.1,Ground.applies,decided,Statutory.Evidence.atTime,Moment.before,Delay.together])
  have frame := (o.ledger.book.history_preserves_facts _ _ _ _ _ found read).2
  have yr' : y.ref = e.ref := by rw [ref,frame]; exact yr
  by_cases eq : y = e
  · exact eq ▸ est
  have no := (checks e m ref time).2.2
  have bad : EndChecks.conflict c a.cut e = true :=
    List.any_eq_true.mpr ⟨y,mem,by simp [yr',yi,id,yt,eq,Delay.Side.reached,reached]⟩
  rw [bad] at no
  contradiction

end Obligations.Audit.HistoryCertain
