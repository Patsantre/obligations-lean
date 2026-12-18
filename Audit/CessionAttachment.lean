import Audit.CessionGaps
namespace Obligations.Audit.Cession
open AssignedSetoff (Reading)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Цепочка идентификации на исходном интерфейсе. Запись о каждой проверке
относится к той же выписке и заявлению, что и фактическая проводка. -/
def Attached (a : Input) (p : Raw) :=
  (admission a).review a.cut = .ok p.1 ∧
  p.2.basis = basis a ∧ p.2.notice.id = offsetId ∧
  p.2.notice.active.target = (basis a).counter ∧
  p.2.notice.delivered = some a.cut ∧
  p.2.ledger.PairedToSource (book a) [p.2.notice] ∧
  ∃ f, (admission a).fileThrough a.cut a.cut = .ok f ∧
    let c := principal f
    p.2.notice = declaration a c ∧
    AssignedSetoff.FromAccount c p.2.notice (basis a) p.2 ∧
    AssignedSetoff.GrantTrace c.denominated (book a) p.2.notice p.2 ∧
    AssignedSetoff.Targets (book a) c.price.target p.2.notice p.2.ledger

private theorem evaluated (a : Input) (p : Raw) (ok : run a = .ok p) :
    (admission a).review a.cut = .ok p.1 ∧
    ∃ f, (admission a).fileThrough a.cut a.cut = .ok f ∧
      AssignedSetoff.assess (principal f) (book a) (basis a)
        (declaration a (principal f)) a.reading = .ok (some p.2) := by
  unfold run execute at ok
  cases e : (admission a).review a.cut with
  | error => simp [e,Except.mapError,bind,Except.bind] at ok
  | ok v =>
    cases k : (admission a).fileThrough a.cut a.cut with
    | error => simp [e,k,Except.mapError,bind,Except.bind] at ok
    | ok f =>
      cases l : AssignedSetoff.assess (principal f) (book a) (basis a)
        (declaration a (principal f)) a.reading with
      | error => simp [e,k,l,id,Except.mapError,bind,Except.bind] at ok
      | ok x =>
        cases x with
        | none => simp [e,k,l,id,Except.mapError,bind,Except.bind,throw,MonadExceptOf.throw] at ok
        | some r =>
          simp [e,k,l,id,Except.mapError,bind,Except.bind,pure,Except.pure] at ok
          subst p
          exact ⟨rfl,f,rfl,l⟩

theorem identified (a : Input) (h : Admissible a) (p : Raw) (ok : run a = .ok p) :
    Attached a p := by
  obtain ⟨v,f,file,assess⟩ := evaluated a p ok
  let c := principal f
  let n := declaration a c
  have account := AssignedSetoff.assessed_account _ _ _ _ _ _ _ _ assess
  have saved := account
  obtain ⟨t,state,delivered,_,notice,source,_⟩ := account
  have raw : AssignedSetoff.assessOn c.denominated (book a) (basis a) n a.reading =
      .ok (some p.2) := assess
  have paired := ((AssignedSetoff.assessed_details _ _ _ _ _ _ _ _ raw).2 t delivered).2
  have targets := AssignedSetoff.assessed_targets _ _ _ _ _ _ _ _ raw
  have trace := AssignedSetoff.assessed_grant _ _ _ _ _ _ _ _ raw
  refine ⟨v,source,?_,?_,?_,?_,f,file,notice,?_,?_,?_⟩
  · rw [notice]; rfl
  · rw [notice]; rfl
  · rw [notice]
    change some (day a.cut.day) = some a.cut
    rw [h.cut]
    rfl
  · rw [notice]; exact paired
  · rw [notice]; exact saved
  · rw [notice]; exact trace
  · rw [notice]; exact targets

theorem protected_units (a : Input) (h : Admissible a) (p : Raw) (ok : run a = .ok p) :
    SetoffPostingConsistency.volume offsetId p.2.ledger.book.records = 2 * p.2.applied ∧
    ∀ m ∈ p.2.ledger.entries, SetoffPostingConsistency.UnitsExcluded p.2.ledger m := by
  obtain ⟨_,_,id,_,_,paired,_⟩ := identified a h p ok
  constructor
  · rw [← id]
    exact SetoffPostingConsistency.public_volume _ _ _ paired p.2.notice.id (by exact List.Mem.head _)
  · exact fun m mem => SetoffPostingConsistency.paired_units_excluded _ _ _ paired m mem

end Obligations.Audit.Cession
