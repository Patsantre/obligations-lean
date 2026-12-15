import Audit.AssessmentReady

namespace Obligations.Audit.BoundaryAgreement
open AssignedSetoff
open Surety (Moment)
open ClaimTransfer.Defences (NoticeDates)
variable {P : Type}

abbrev Trial (P : Type) := Setoff.Notice P → Option Moment → Except Issue (Setoff.Result P)

def dated (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P) (l : Setoff.Result P) :=
  f n d.certain = .ok l ∧
  (d.earliestPossible ≠ d.certain →
    ∃ b, f n d.earliestPossible = .ok b ∧ b.entries = l.entries)

/-- Проверяются только варианты, требуемые выбранной трактовкой.
При открытом вопросе о досрочности сопоставляются именно проводки. -/
def ready (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P) (scope : EarlyScope)
    (l : Setoff.Result P) : Prop :=
  let ordinary := {n with activeEarlyByLaw := none}
  match n.activeEarlyByLaw, scope with
  | none, _ | _, .includesAssignee => dated f d n l
  | _, .originalOnly => dated f d ordinary l
  | some _, .unresolved => dated f d n l ∧ ∃ b, dated f d ordinary b ∧ b.entries = l.entries

variable {p : Setoff.Result P → Prop}

theorem liftDate (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P) (l : Setoff.Result P)
    (ok : dated f d n l)
    (proof : ∀ t v, f n t = .ok v → p v) :
    ∃ h : p l, compareDates d (fun t => certified (f n t) p (proof t)) = .ok ⟨l,h⟩ := by
  refine ⟨proof _ _ ok.1, AssessmentReady.dates _ _ _ (AssessmentReady.cert_ok _ _ _ _ ok.1) ?_⟩
  intro diff
  obtain ⟨b,h,e⟩ := ok.2 diff
  exact ⟨⟨b,proof _ _ h⟩,AssessmentReady.cert_ok _ _ _ _ h,e⟩

theorem liftChoice (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P) (scope : EarlyScope)
    (l : Setoff.Result P) (ok : ready f d n scope l)
    (proof : ∀ m : Setoff.Notice P, (m = n ∨ m = {n with activeEarlyByLaw := none}) →
      ∀ t v, f m t = .ok v → p v) :
    ∃ h : p l, chooseEarly n scope (fun m variant =>
      compareDates d (fun t => certified (f m t) p (proof m variant t))) = .ok ⟨l,h⟩ := by
  cases h : n.activeEarlyByLaw with
  | none =>
    simp only [ready,h] at ok
    simp only [chooseEarly,h]
    exact liftDate f d n l ok (proof _ (.inl rfl))
  | some t =>
    cases scope <;> simp only [ready,h] at ok
    · obtain ⟨full,b,other,eq⟩ := ok
      obtain ⟨a,run⟩ := liftDate f d n l full (proof _ (.inl rfl))
      obtain ⟨c,second⟩ := liftDate f d _ b other (proof _ (.inr rfl))
      exact ⟨a,AssessmentReady.unresolved _ _ _ run (fun _ => ⟨⟨b,c⟩,second,eq⟩)⟩
    · simp only [chooseEarly,h]
      exact liftDate f d _ l ok (proof _ (.inr rfl))
    · simp only [chooseEarly,h]
      exact liftDate f d n l ok (proof _ (.inl rfl))

end Obligations.Audit.BoundaryAgreement
