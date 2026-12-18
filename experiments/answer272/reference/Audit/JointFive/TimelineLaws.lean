import Audit.JointFive.Timeline
namespace Obligations.Audit.JointFive.Timeline
open Cession (principal declaration)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12288

theorem screen_ok (d : Dates) (m : Meaning) :
    selected d m = true ↔ screen d m =
      .ok (if premature d then .deferUntilOpen else .unchanged) := by
  unfold selected screen
  cases m <;> cases d.opens.before d.basis <;> cases d.known.before d.assessment <;>
    cases d.assessment.before d.declaration <;> cases premature d <;> simp

theorem screened (f : File) :
    throughFilter f = if selected f.dates f.meaning then some (direct f) else none := by
  unfold throughFilter direct
  by_cases h : selected f.dates f.meaning = true
  · rw [if_pos h,if_pos h,(screen_ok ..).mp h]
  · rw [if_neg h,if_neg h]

theorem not_selected (f : File) (h : selected f.dates f.meaning = false) :
    ∃ why, screen f.dates f.meaning = .error why ∧ direct f = .error why := by
  unfold selected at h
  unfold direct screen
  cases m : f.meaning <;> cases u : f.dates.opens.before f.dates.basis <;>
    cases v : f.dates.known.before f.dates.assessment <;>
    cases w : f.dates.assessment.before f.dates.declaration <;>
    cases t : premature f.dates <;> simp_all

theorem via_filter (f : File) (z : Result) :
    throughFilter f = some (.ok z) ↔ direct f = .ok z := by
  rw [screened]
  cases h : selected f.dates f.meaning
  · obtain ⟨_,_,bad⟩ := not_selected f h
    simp [bad]
  · simp

theorem trace (f : File) (z : Result) (run : direct f = .ok z) :
    z.original = f ∧ screen f.dates f.meaning = .ok z.treatment ∧ raw f = .ok z.result := by
  unfold direct at run
  cases s : screen f.dates f.meaning with
  | error _ => rw [s] at run; contradiction
  | ok t =>
    rw [s] at run
    cases r : raw f with
    | error _ => simp [proceed,r] at run
    | ok p =>
      simp [proceed,r] at run
      subst z
      exact ⟨rfl,rfl,rfl⟩

theorem deferral (d : Dates) (m : Meaning) :
    screen d m = .ok .deferUntilOpen ↔
      d.opens.before d.basis = false ∧ d.known.before d.assessment = false ∧
      d.assessment.before d.declaration = false ∧ premature d = true ∧
      m = .priorDateWithDeferral := by
  unfold screen
  cases m <;> cases d.opens.before d.basis <;> cases d.known.before d.assessment <;>
    cases d.assessment.before d.declaration <;> cases premature d <;> simp

theorem origin (f : File) (p : Cession.Raw) (ok : raw f = .ok p) :
    f.admission.review f.input.cut = .ok p.1 ∧
    ∃ r, f.admission.fileThrough f.input.cut f.input.cut = .ok r ∧
      AssignedSetoff.assess (principal r) f.book f.origin
        (f.issue (declaration f.input (principal r))) f.reading = .ok (some p.2) := by
  change Cession.execute f.input f.admission f.book f.origin f.issue = _ at ok
  unfold Cession.execute at ok
  have reading : f.input.reading = f.reading := rfl
  cases e : f.admission.review f.input.cut with
  | error => simp [e,Except.mapError,bind,Except.bind] at ok
  | ok v =>
    cases k : f.admission.fileThrough f.input.cut f.input.cut with
    | error => simp [e,k,Except.mapError,bind,Except.bind] at ok
    | ok r =>
      cases s : AssignedSetoff.assess (principal r) f.book f.origin
          (f.issue (declaration f.input (principal r))) f.reading with
      | error => simp [e,k,reading,s,Except.mapError,bind,Except.bind] at ok
      | ok x =>
        cases x with
        | none => simp [e,k,reading,s,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw] at ok
        | some b =>
          simp [e,k,reading,s,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
          subst p
          exact ⟨rfl,r,rfl,s⟩

/-- Привязка именно к отобранной уступке, активному требованию,
заявлению должника и связанным с ним двум сторонам проводки. -/
theorem attached (f : File) (z : Result) (run : direct f = .ok z) :
    let p := z.result.2
    let n := p.notice
    p.basis = f.origin ∧ n.id = Cession.offsetId ∧ n.active.target = f.duty.target ∧
    n.declarant = Cession.debtor ∧ n.recipient = Cession.buyer ∧
    n.limit = some f.deal.cap ∧ n.delivered = some f.dates.declaration ∧
    p.ledger.PairedToSource f.book [n] ∧
    ∃ r, f.admission.fileThrough f.input.cut f.input.cut = .ok r ∧
      let c := principal r
      n = f.issue (declaration f.input c) ∧ AssignedSetoff.FromAccount c n f.origin p ∧
      AssignedSetoff.GrantTrace c.denominated f.book n p ∧
      AssignedSetoff.Targets f.book c.price.target n p.ledger := by
  obtain ⟨_,r,file,assess⟩ := origin f z.result (trace f z run).2.2
  let c := principal r
  let n := f.issue (declaration f.input c)
  have account := AssignedSetoff.assessed_account _ _ _ _ _ _ _ _ assess
  have saved := account
  obtain ⟨t,_,delivered,_,notice,source,_⟩ := account
  have lower : AssignedSetoff.assessOn c.denominated f.book f.origin n f.reading =
      .ok (some z.result.2) := assess
  have paired := ((AssignedSetoff.assessed_details _ _ _ _ _ _ _ _ lower).2 t delivered).2
  have targets := AssignedSetoff.assessed_targets _ _ _ _ _ _ _ _ lower
  have grant := AssignedSetoff.assessed_grant _ _ _ _ _ _ _ _ lower
  refine ⟨source,?_,?_,?_,?_,?_,?_,?_,r,file,notice,?_,?_,?_⟩
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]; exact paired
  · rw [notice]; exact saved
  · rw [notice]; exact grant
  · rw [notice]; exact targets

end Obligations.Audit.JointFive.Timeline
