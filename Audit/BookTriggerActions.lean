import Audit.BookLodgeTraceTests
namespace Obligations.Audit.BookTrigger
open PerformanceTerm ConditionalPerformance UnilateralExercise

def earliest (day : Nat) : List Trigger → Option Nat
  | [] => none
  | a :: xs => match a.dateAsOf day, earliest day xs with
    | none, k | k, none => k
    | some i, some j => some (min i j)

def byDate (xs : List Trigger) (day last : Nat) :=
  ∃ a ∈ xs, ∃ d, a.dateAsOf day = some d ∧ d ≤ last

theorem earliest_iff (xs : List Trigger) (day last : Nat) :
    (earliest day xs).any (· ≤ last) = true ↔ byDate xs day last := by
  unfold byDate
  induction xs with
  | nil => simp [earliest,Option.any]
  | cons a xs ih =>
    have mn (x y : Nat) : min x y ≤ last ↔ x ≤ last ∨ y ≤ last := by omega
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih,earliest]
    cases a.dateAsOf day <;> cases earliest day xs <;> simp [Option.any,mn]

theorem past (a : Trigger) (day d : Nat) (h : a.dateAsOf day = some d) : d ≤ day := by
  have v (x : Option Nat) : (x.bind (fun k => if k ≤ day then some k else none)) = some d → d ≤ day := by
    cases x with
    | none => simp
    | some k =>
      by_cases e : k ≤ day <;> simp [e] <;> intro t <;> omega
  unfold Trigger.dateAsOf at h
  cases hr : a.ruling <;> rw [hr] at h
  case none => exact v a.occurredOn h
  case some r =>

    by_cases b : r.availableOn ≤ day
    · simp only [if_pos b] at h
      exact v r.recognizedOccurrence h
    simp only [if_neg b] at h
    exact v a.occurredOn h

def snapshot (xs : List Trigger) (day : Nat) : Trigger := ⟨earliest day xs,none⟩

theorem read_back (xs : List Trigger) (day : Nat) :
    (snapshot xs day).dateAsOf day = earliest day xs := by
  change ((earliest day xs).bind fun k => if k ≤ day then some k else none) = _
  cases h : earliest day xs with
  | none => rfl
  | some k =>
    have t : k ≤ day := by
      obtain ⟨a,m,d,e,_⟩ := (earliest_iff xs day k).mp (by simp [h,Option.any])
      have u := (earliest_iff xs day day).mpr ⟨a,m,d,e,past a day d e⟩
      simpa [h,Option.any] using u
    simp [t]

def covers (fs : List AbsenceFinding) (day last : Nat) :=
  ∃ f ∈ fs, f.availableOn ≤ day ∧ last ≤ f.coversThrough

def result (xs : List Trigger) (fs : List AbsenceFinding) (day last : Nat) :=
  (omissionAt last (snapshot xs day) fs day).status day

theorem result_rule (xs : List Trigger) (fs : List AbsenceFinding) (day last : Nat) :
    result xs fs day last =
      if (earliest day xs).any (· ≤ last) then .failed else
      if day < last then .waiting else
      if fs.any (fun f => f.availableOn ≤ day && last ≤ f.coversThrough) then .met last
      else .evidenceMissing := by
  simp only [result,omissionAt,Condition.status,read_back]
  cases fs.any (fun f => f.availableOn ≤ day && last ≤ f.coversThrough) <;> simp [Option.any]

end Obligations.Audit.BookTrigger
