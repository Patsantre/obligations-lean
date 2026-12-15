import Audit.BoundaryAgreement

namespace Obligations.Audit.BoundaryAgreement
open AssignedSetoff
open ClaimTransfer.Defences (NoticeDates)
variable {P : Type} {p : Setoff.Result P → Prop}

private theorem raw {x : Except Issue (Setoff.Result P)} (proof : ∀ v, x = .ok v → p v)
    (a : {v // p v}) (run : certified x p proof = .ok a) : x = .ok a.val := by
  cases x <;> simp [certified] at run
  subst a
  rfl

theorem reflectDate (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P)
    (proof : ∀ t v, f n t = .ok v → p v) (a : {v // p v})
    (run : compareDates d (fun t => certified (f n t) p (proof t)) = .ok a) :
    dated f d n a.val := by
  let k := fun t => certified (f n t) p (proof t)
  change compareDates d k = .ok a at run
  cases h : k d.certain with
  | error => simp [compareDates,h,bind,Except.bind] at run
  | ok m =>
    have first := raw (proof _) m h
    by_cases same : d.earliestPossible = d.certain
    · simp [compareDates,h,same,bind,Except.bind,pure,Except.pure] at run
      subst a
      exact ⟨first,fun diff => False.elim (diff same)⟩
    cases e : k d.earliestPossible with
    | error => simp [compareDates,h,same,e,bind,Except.bind] at run
    | ok b =>
      by_cases eq : b.val.entries = m.val.entries
      · simp [compareDates,h,same,e,eq,bind,Except.bind,pure,Except.pure] at run
        subst a
        exact ⟨first,fun _ => ⟨_,raw (proof _) b e,eq⟩⟩
      simp [compareDates,h,same,e,eq,bind,Except.bind,throw,MonadExceptOf.throw] at run

theorem reflectChoice (f : Trial P) (d : NoticeDates) (n : Setoff.Notice P) (scope : EarlyScope)
    (proof : ∀ m : Setoff.Notice P, (m = n ∨ m = {n with activeEarlyByLaw := none}) →
      ∀ t v, f m t = .ok v → p v) (a : {v // p v})
    (run : chooseEarly n scope (fun m variant =>
      compareDates d (fun t => certified (f m t) p (proof m variant t))) = .ok a) :
    ready f d n scope a.val := by
  let k := fun m variant => compareDates d (fun t => certified (f m t) p (proof m variant t))
  change chooseEarly n scope k = .ok a at run
  cases h : n.activeEarlyByLaw with
  | none =>
    simp only [chooseEarly,h] at run
    simp only [ready,h]
    exact reflectDate _ _ _ (proof _ (.inl rfl)) _ run
  | some t =>
    cases scope <;> simp only [chooseEarly,h] at run <;> simp only [ready,h]
    · cases x : k n (.inl rfl) <;>
        cases y : k {n with activeEarlyByLaw := none} (.inr rfl) <;>
        simp only [x,y] at run
      all_goals try contradiction
      all_goals split at run <;> try contradiction
      rename_i m b eq
      have ha : m = a := Except.ok.inj run
      subst a
      exact ⟨reflectDate _ _ _ (proof _ (.inl rfl)) _ x,
        _,reflectDate _ _ _ (proof _ (.inr rfl)) _ y,(eq_of_beq eq).symm⟩
    · exact reflectDate _ _ _ (proof _ (.inr rfl)) _ run
    · exact reflectDate _ _ _ (proof _ (.inl rfl)) _ run

end Obligations.Audit.BoundaryAgreement
