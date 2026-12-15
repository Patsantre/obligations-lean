import Audit.BookAutonomyTests
import Obligations.GuaranteeVariation
namespace Obligations.Audit.BookRevision
open IndependentGuarantee IndependentGuarantee.Variation
variable {K P A : Type}

def replay (action : Change K → A → Option A) (keep : Effective K → Bool)
    (rs : List (Effective K)) (init : Option A) :=
  rs.foldl (fun x r => if keep r then x.bind (action r.change) else x) init

def update (c : Change K) (g : Terms K P) := c.apply g

theorem filtered (keep : Effective K → Bool) (rs : List (Effective K))
    (init : Option (Terms K P)) :
    (rs.filter keep).foldl (fun x r => x.bind (fun g => r.change.apply g)) init =
      replay update keep rs init := by
  induction rs generalizing init with
  | nil => rfl
  | cons r rs ih => cases h : keep r <;> simp [List.filter,h,replay,update] at * <;> apply ih

def consent [DecidableEq K] (s : State K P) (t known : Moment) (r : Effective K) :=
  s.principalAssents.any (fun a =>
    a.id = r.id && byTime a.atTime known && (byTime a.atTime t || a.coversEarlierPayments))

def inside [DecidableEq K] (s : State K P) (t known : Moment) (r : Effective K) :=
  byTime r.atTime t && consent s t known r

theorem internal_eq [DecidableEq K] (s : State K P) (t known : Moment) :
    s.internal t known = replay update (inside s t known) s.revisions (some s.initial) :=
  filtered (inside s t known) s.revisions (some s.initial)

theorem projection (read : Terms K P → A) (act : Change K → A → Option A)
    (step : ∀ c g, (update c g).map read = act c (read g))
    (keep : Effective K → Bool) (rs : List (Effective K)) (init : Option (Terms K P)) :
    (replay update keep rs init).map read = replay act keep rs (init.map read) := by
  induction rs generalizing init with
  | nil => rfl
  | cons r rs ih =>
    simp only [replay,List.foldl] at *
    rw [ih]
    cases keep r <;> cases init <;> simp [step]

end Obligations.Audit.BookRevision
