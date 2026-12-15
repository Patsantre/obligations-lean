import Audit.BookOrderFormCommonUnionCalendarCourtVersions
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace FromForm
variable {B : Type} [DecidableEq B] (z : Intake.Packet P B)
  (rows : List (Notice String)) (o : Order) (s : Summary String P)
open BookSuretyPayment
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace Common
open Timeline Timeline.Slices Timeline.Slices.Vouchers
namespace Union
namespace Calendar
namespace Court
open Damages.DefaultInterest CurrencyClause
namespace Recovered

variable {X Q : Type} (test : Q → X → Bool) (xs : List X)

def acceptsAll (qs : List Q) (x : X) := ∀ q ∈ qs, test q x = true
def consistentSet (qs : List Q) := xs.any fun x => qs.all fun q => test q x

theorem consistent_exact (qs : List Q) :
    consistentSet test xs qs = true ↔ ∃ x ∈ xs, acceptsAll test qs x := by
  simp only [consistentSet,List.any_eq_true,List.all_eq_true,acceptsAll]

def reduce : List Q → List Q → List Q
  | keep, [] => keep
  | keep, q :: qs =>
    if consistentSet test xs (keep ++ qs)
    then reduce (q :: keep) qs
    else reduce keep qs

theorem bounds (keep qs : List Q) :
    (∀ q ∈ keep, q ∈ reduce test xs keep qs) ∧
    (∀ q ∈ reduce test xs keep qs, q ∈ keep ∨ q ∈ qs) := by
  induction qs generalizing keep with
  | nil => simp [reduce]
  | cons q qs ih =>
    rw [reduce]
    split
    · obtain ⟨inc,sub⟩ := ih (q :: keep)
      refine ⟨fun _ h => inc _ (.tail _ h),?_⟩
      intro r m
      rcases sub r m with a|b
      · rcases List.mem_cons.mp a with rfl|e
        · exact .inr (.head _)
        exact .inl e
      exact .inr (.tail _ b)
    obtain ⟨inc,sub⟩ := ih keep
    exact ⟨inc,fun r h => (sub r h).imp_right (fun k => .tail _ k)⟩

theorem appendIff (q : Q) (ls rs : List Q) : q ∈ ls ++ rs ↔ q ∈ ls ∨ q ∈ rs := by
  induction ls with
  | nil => simp
  | cons a ls ih => simp only [List.cons_append,List.mem_cons,ih,or_assoc]

theorem fails (keep qs : List Q) (bad : consistentSet test xs (keep ++ qs) ≠ true) :
    consistentSet test xs (reduce test xs keep qs) ≠ true := by
  induction qs generalizing keep with
  | nil => simpa [reduce] using bad
  | cons q qs ih =>
    rw [reduce]
    split
    · apply ih
      simp only [ne_eq,consistent_exact] at bad ⊢
      rintro ⟨x,m,h⟩
      apply bad
      refine ⟨x,m,?_⟩
      simp only [acceptsAll,appendIff,List.mem_cons] at h ⊢
      intro r e
      apply h
      exact e.elim (fun a => .inl (.inr a)) (fun b => b.imp_left Or.inl)
    exact ih _ (by assumption)

theorem essential (keep qs : List Q) (q : Q) (m : q ∈ reduce test xs keep qs) :
    q ∈ keep ∨ ∃ x ∈ xs, ∀ r ∈ reduce test xs keep qs, r ≠ q → test r x = true := by
  induction qs generalizing keep with
  | nil => exact .inl m
  | cons a qs ih =>
    rw [reduce] at m ⊢
    split at m
    · rename_i h
      rw [if_pos h]
      rcases ih (a :: keep) m with k|w
      · rcases List.mem_cons.mp k with rfl|e
        · obtain ⟨x,n,ok⟩ := (consistent_exact ..).mp h
          refine .inr ⟨x,n,?_⟩
          intro r j ne
          apply ok
          rw [appendIff]
          exact ((bounds test xs (q :: keep) qs).2 _ j).imp_left
            (fun v => (List.mem_cons.mp v).resolve_left ne)
        exact .inl e
      exact .inr w
    rename_i h
    rw [if_neg h]
    exact ih keep m

def diagnose (qs : List Q) :=
  if consistentSet test xs qs then none else some (reduce test xs [] qs)

theorem diagnose_exact (qs : List Q) :
    diagnose test xs qs = none ↔ ∃ x ∈ xs, acceptsAll test qs x := by
  rw [← consistent_exact,diagnose]
  split <;> simp_all

theorem irreducible (qs conflict : List Q) (h : diagnose test xs qs = some conflict) :
    (∀ q ∈ conflict, q ∈ qs) ∧ (¬ ∃ x ∈ xs, acceptsAll test conflict x) ∧
    ∀ q ∈ conflict, ∃ x ∈ xs, ∀ r ∈ conflict, r ≠ q → test r x = true := by
  unfold diagnose at h
  split at h
  · contradiction
  rename_i bad
  cases h
  refine ⟨fun q m => ((bounds test xs [] qs).2 q m).resolve_left (by simp),?_,?_⟩
  · rw [← consistent_exact]
    exact fails test xs [] qs bad
  exact fun q m => (essential test xs [] qs q m).resolve_left (by simp)

end Recovered
end Court
end Calendar
end Union
end Common
end FromForm
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
