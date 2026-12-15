import Audit.BookRevisionSurvival
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

def affects (f : Field K P A) (c : Change K) :=
  revokes c || (f.write c).isSome

theorem irrelevant (f : Field K P A) (c : Change K) (h : affects f c = false) (v : Option A) :
    v.bind (edit f.write c) = v := by
  have hh : revokes c = false ∧ f.write c = none := by
    cases e : f.write c <;> simp [affects,e] at *
    exact h
  cases v <;> cases c <;> simp [revokes,edit,hh.2] at *

theorem same_field (f : Field K P A) (a b : Effective K → Bool)
    (rs : List (Effective K)) (init : Option A)
    (eq : ∀ r ∈ rs, affects f r.change = true → a r = b r) :
    replay (edit f.write) a rs init = replay (edit f.write) b rs init := by
  induction rs generalizing init with
  | nil => rfl
  | cons r rs ih =>
    have step : (if a r then init.bind (edit f.write r.change) else init) =
        (if b r then init.bind (edit f.write r.change) else init) := by
      cases h : affects f r.change
      · simp [irrelevant f _ h]
      rw [eq r (by simp) h]
    simp only [replay,List.foldl] at *
    rw [step]
    exact ih _ (fun x hx => eq x (by simp [hx]))

theorem agreed [DecidableEq K] (f : Field K P A) (s : State K P) (t known : Moment)
    (h : ∀ r ∈ s.revisions, byTime r.atTime t = true → affects f r.change = true →
      consent s t known r = true) :
    (s.external t).map f.read = (s.internal t known).map f.read := by
  rw [external_field,internal_field]
  apply same_field
  intro r hr touch
  cases e : byTime r.atTime t
  · simp [inside,e]
  simp [inside,e,h r hr e touch]

end Obligations.Audit.BookRevision
