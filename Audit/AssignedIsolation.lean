import Audit.AssignedDelta

namespace Obligations.Audit.AssignedIsolation
open AssignedExecution AssignedCoverage AssignedSetoff
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

theorem clean (date : AssignedBar.delivered a) (valid : shared a o) :
    priceCollision a.history.other (target a) = false := by
  cases h : priceCollision a.history.other (target a) with
  | false => rfl
  | true =>
    have run := (AssignedExecution.exact a o date).mp valid
    have err := rejectCollision a.history.price a.history.other a.history.basis a.history.notice
      a.reading.1 a.history.awareness a.reading.2 a.cut date.1 h
    exact False.elim (by cases err.symm.trans run)

theorem separate (date : AssignedBar.delivered a) (valid : shared a o) :
    (∀ d ∈ a.history.other.duties, d.target ≠ target a) ∧
    (∀ r ∈ a.history.other.records, r.target ≠ target a) ∧
    (∀ p ∈ a.history.other.pacts, ∀ leg ∈ p.legs, leg.target ≠ target a) := by
  have isolated := clean a o date valid
  unfold priceCollision at isolated
  refine ⟨?_,?_,?_⟩
  · intro d m eq
    have bad : a.history.other.duties.any (·.target == target a) = true :=
      List.any_eq_true.mpr ⟨d,m,by simp [eq]⟩
    simp [bad] at isolated
  · intro r m eq
    have bad : a.history.other.records.any (·.target == target a) = true :=
      List.any_eq_true.mpr ⟨r,m,by simp [eq]⟩
    simp [bad] at isolated
  intro p m leg n eq
  have bad : a.history.other.pacts.any (fun p => p.legs.any (·.target == target a)) = true :=
    List.any_eq_true.mpr ⟨p,m,List.any_eq_true.mpr ⟨leg,n,by simp [eq]⟩⟩
  simp [bad] at isolated

def leg (r : Discharge.Record String P) (m : Setoff.Match) :=
  r.ground = .setoff m.declaration ∧ r.when = m.effective ∧
  (∃ known, r.happened = .decided true known) ∧
  (r.extent = .part m.activePart ∨
    (r.extent = .part m.passivePart ∧ m.passiveRef = (r.target.contract,r.target.duty)))

theorem source {base rows : List (Discharge.Record String P)} {ms : List Setoff.Match}
    (pairs : Setoff.PairedRecords base rows ms) (r : Discharge.Record String P) (m : r ∈ rows) :
    r ∈ base ∨ ∃ x ∈ ms, leg r x := by
  induction pairs with
  | initial => exact .inl m
  | post _ x active passive key known ref ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact .inr ⟨x,.head _,rfl,rfl,⟨known,rfl⟩,.inl rfl⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact .inr ⟨x,.head _,rfl,rfl,⟨known,rfl⟩,.inr ⟨rfl,ref⟩⟩
    rcases ih m with old | ⟨y,h,e⟩
    · exact .inl old
    exact .inr ⟨y,.tail _ h,e⟩

theorem priceRows (date : AssignedBar.delivered a) (valid : shared a o)
    (r : Discharge.Record String P) (m : r ∈ o.ledger.book.records) (price : r.target = target a) :
    ∃ x ∈ o.ledger.entries, leg r x := by
  have pair := AssignedBar.paired a o ((AssignedExecution.exact a o date).mp valid)
  rcases source pair r m with old | ⟨x,h,e⟩
  · exact False.elim ((separate a o date valid).2.1 r (List.mem_filter.mp old).1 price)
  exact ⟨x,MoveDates.reverseMember h,e⟩

theorem noPacts (date : AssignedBar.delivered a) (valid : shared a o) :
    ∀ p ∈ o.ledger.book.pacts, ∀ leg ∈ p.legs, leg.target ≠ target a := by
  have prior := (separate a o date valid).2.2
  obtain ⟨_,_,_,fr,_⟩ := valid
  rw [fr.2]
  exact prior

end Obligations.Audit.AssignedIsolation
