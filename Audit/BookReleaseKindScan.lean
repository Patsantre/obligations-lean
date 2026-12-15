import Audit.BookTripleTests
import Obligations.PerformanceAfterLiability
namespace Obligations.Audit.BookReleaseKind
open Damages.PerformanceAfterLiability
open Surety (Moment)
variable {K P A : Type}

abbrev Test (K : Type) := Moment → Moment → Except (Issue K) (Option Reason)

def scan (xs : List (Test K)) (cut known : Moment) (prior : Option (Issue K)) :
    Except (Issue K) Status := do
  let mut unresolved := prior
  for g in xs do
    match g cut known with
    | .ok (some reason) => return .released reason
    | .ok none => pure ()
    | .error why => unresolved := unresolved.orElse fun _ => some why
  if let some why := unresolved then throw why
  return .retained

theorem retained (xs : List (Test K)) (cut known : Moment) (prior : Option (Issue K)) :
    scan xs cut known prior = .ok .retained ↔
      prior = none ∧ ∀ g ∈ xs, g cut known = .ok none := by
  induction xs generalizing prior with
  | nil => cases prior <;> simp [scan,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure,throw]
  | cons g xs ih =>
    cases h : g cut known with
    | error e =>
      have r : scan (g::xs) cut known prior = scan xs cut known (prior.orElse fun _ => some e) := by
        simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]
      rw [r,ih]
      cases prior <;> simp [h,Option.orElse]
    | ok o =>
      cases o with
      | none =>
        have r : scan (g::xs) cut known prior = scan xs cut known prior := by
          simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]
        rw [r,ih]; simp [h]
      | some a => simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]
theorem released (xs : List (Test K)) (cut known : Moment) (prior : Option (Issue K)) :
    (∃ why, scan xs cut known prior = .ok (.released why)) ↔
      ∃ g ∈ xs, ∃ why, g cut known = .ok (some why) := by
  induction xs generalizing prior with
  | nil => cases prior <;> simp [scan,List.forIn,List.forIn.loop,bind,Except.bind,pure,Except.pure,throw]
  | cons g xs ih =>
    cases h : g cut known with
    | error e =>
      have r : scan (g::xs) cut known prior = scan xs cut known (prior.orElse fun _ => some e) := by
        simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]
      rw [r,ih]
      simp [h]
    | ok o =>
      cases o with
      | none =>
        have r : scan (g::xs) cut known prior = scan xs cut known prior := by
          simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]
        rw [r,ih]; simp [h]
      | some a => simp [scan,List.forIn,List.forIn.loop,h,bind,Except.bind,pure,Except.pure]

end Obligations.Audit.BookReleaseKind
