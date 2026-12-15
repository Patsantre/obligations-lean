import Audit.BookRevisionFields
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

def revokes : Change K → Bool
  | .revoke => true
  | _ => false

theorem survives (keep : Effective K → Bool) (rs : List (Effective K))
    (init : Option (Terms K P)) :
    (replay update keep rs init).isSome = true ↔ init.isSome = true ∧
      ∀ r ∈ rs, keep r = true → revokes r.change = false := by
  induction rs generalizing init with
  | nil => simp [replay]
  | cons r rs ih =>
    simp only [replay,List.foldl] at *
    rw [ih]
    have step (b : Bool) (c : Change K) :
        (if b then init.bind (update c) else init).isSome = true ↔
          init.isSome = true ∧ (b = true → revokes c = false) := by
      cases b <;> cases init <;> cases c <;> simp [update,Change.apply,revokes]
    rw [step]
    simp [and_assoc]

theorem external_live (s : State K P) (t : Moment) :
    (s.external t).isSome = true ↔
      ∀ r ∈ s.revisions, byTime r.atTime t = true → revokes r.change = false := by
  let v := replay update (fun r : Effective K => byTime r.atTime t) s.revisions (some s.initial)
  have he : (s.external t).isSome = v.isSome := by
    change (v.map (fun g => ({g with beneficiary := s.holderAt t} : Terms K P))).isSome = v.isSome
    cases v <;> rfl
  rw [he]
  simp [v,survives]

theorem internal_live [DecidableEq K] (s : State K P) (t known : Moment) :
    (s.internal t known).isSome = true ↔
      ∀ r ∈ s.revisions, byTime r.atTime t = true → consent s t known r = true →
        revokes r.change = false := by
  rw [internal_eq,survives]
  simp [inside]

theorem one_way [DecidableEq K] (s : State K P) (t known : Moment)
    (live : (s.external t).isSome = true) : (s.internal t known).isSome = true :=
  (internal_live ..).mpr fun r h seen _ => (external_live ..).mp live r h seen

end Obligations.Audit.BookRevision
