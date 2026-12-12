import Audit.CapitalOrder

namespace Obligations.Audit.CapitalPreparation
open IndependentGuarantee Variation CapitalSweep CapitalOrder
variable {K P : Type}

abbrev Progress (K P : Type) := MProd (List (Receipt K P))
  (MProd (List (Receipt K P)) (List (PaymentBasis K P)))

def times (bs : List (PaymentBasis K P)) := bs.map PaymentBasis.atTime

theorem collect {xs : List (Outlay K P)}
    {step : Outlay K P → Progress K P → Except Error (ForInStep (Progress K P))}
    {init out : Progress K P} (run : List.forIn.loop step xs init = .ok out)
    (next : ∀ x a b, step x a = .ok b →
      match b with
      | .done _ => False
      | .yield z => times z.snd.snd = x.atTime :: times a.snd.snd) :
    times out.snd.snd = (xs.map Outlay.atTime).reverse ++ times init.snd.snd := by
  induction xs generalizing init with
  | nil =>
    change Except.ok _ = _ at run
    cases run
    rfl
  | cons x xs ih =>
    rw [List.forIn.loop] at run
    cases e : step x init with
    | error err => rw [e] at run; contradiction
    | ok b =>
      have q := next x init b e
      rw [e] at run
      cases b with
      | done z => exact False.elim q
      | yield z =>
        change times z.snd.snd = x.atTime :: times init.snd.snd at q
        rw [ih (init := z) run,q]
        simp [List.reverse_cons]

private theorem branch {α : Type} {p : Prop} [Decidable p] {x y z : α}
    (h : (if p then x else y) = z) : x = z ∨ y = z := by
  split at h
  · exact .inl h
  · exact .inr h

variable [DecidableEq K] [DecidableEq P]

private theorem mapOk {α β γ : Type} {x : Except α β} {f : α → γ} {y : β}
    (h : x.mapError f = .ok y) : x = .ok y := by
  cases x with
  | error => contradiction
  | ok z => exact congrArg Except.ok (Except.ok.inj h)

set_option maxHeartbeats 1500000 in
theorem preparedWith (f : File K P) (m : Recourse K P) (t : Moment) (own : Bool)
    (p : RecoveryPlan K P) (h : f.prepareRecovery m t own = .ok p) :
    (∃ cash, p.state.initial.subject = .money cash ∧
      (if own then m.cover.liability p.state.initial cash t else .ok {}) = .ok p.liability) ∧
    f.stateAt t = .ok p.state ∧ m.returnsThrough t = .ok p.credits ∧
    ∃ xs, f.outlays p.state m t = .ok xs ∧ times p.payments = (xs.map Outlay.atTime).reverse := by
  unfold File.prepareRecovery at h
  replace h := passed h; rcases h with ⟨s,state,h⟩
  dsimp only at h
  cases eq : s.initial.subject <;> rw [eq] at h <;> try contradiction
  replace h := passed h; rcases h with ⟨es,esOk,h⟩
  replace h := passed h; rcases h with ⟨r,run,h⟩
  have ts : times r.snd.snd = (es.map Outlay.atTime).reverse ++ times ([] : List (PaymentBasis K P)) := by
    refine collect run ?_
    intro x a b step
    clear h run
    split at step
    case h_2 => contradiction
    repeat' first
      | (change Except.ok _ = _ at step; cases step; rfl)
      | (change Except.error _ = _ at step; cases step)
      | (replace step := branch step; rcases step with step | step)
      | (replace step := passed step; rcases step with ⟨_,_,step⟩)
      | split at step
  replace h := passed h; rcases h with ⟨cs,returned,h⟩
  split at h
  split at h
  all_goals try contradiction
  all_goals
    replace h := passed h; rcases h with ⟨_,_,h⟩
    split at h
  all_goals
    replace h := passed h; rcases h with ⟨liab,check,h⟩
    change Except.ok _ = _ at h
    cases h
    refine ⟨⟨_,eq,?_⟩,state,returned,es,esOk,by simpa [times] using ts⟩
    split
    all_goals try contradiction
    all_goals first
      | exact mapOk check
      | (change Except.ok _ = _ at check; cases check; rfl)

theorem prepared (f : File K P) (m : Recourse K P) (t : Moment) (own : Bool)
    (p : RecoveryPlan K P) (h : f.prepareRecovery m t own = .ok p) :
    m.returnsThrough t = .ok p.credits ∧
    ∃ xs, f.outlays p.state m t = .ok xs ∧ times p.payments = (xs.map Outlay.atTime).reverse :=
  (preparedWith f m t own p h).2.2

end Obligations.Audit.CapitalPreparation
