import Audit.BookCoercionMoney
namespace Obligations.Audit.BookCoercion
open PerformanceInKind BookFill BookFill.ChargeTests BookReadings

/- С. 34. Экономическое предположение автора проверяется отдельно.
Выгода на каждой дате дана извне. Справедливость и соразмерность
не определяются величиной выгоды. -/
structure Observation where
  day : Nat
  gain : Nat
  deriving DecidableEq

def threshold (history : PerformanceHistory) (start : Nat) : List Observation → Option Nat
  | [] => some 1
  | x :: xs =>
    let k := history.missedPeriods start x.day
    if k = 0 then none
    else (threshold history start xs).map (fun r => max (x.gain / k + 1) r)

variable (history : PerformanceHistory) (start : Nat) (xs : List Observation)

def beats (rate : Nat) := ∀ x ∈ xs, x.gain < rate * history.missedPeriods start x.day

theorem threshold_exact (rate : Nat) :
    (∃ n, threshold history start xs = some n ∧ n ≤ rate) ↔
      0 < rate ∧ beats history start xs rate := by
  induction xs with
  | nil => simp [threshold,beats]; omega
  | cons x xs ih =>
    let k := history.missedPeriods start x.day
    by_cases zero : k = 0
    · simp [threshold,beats,show history.missedPeriods start x.day = 0 from zero,Nat.not_lt_zero]
    have pos : 0 < k := Nat.pos_of_ne_zero zero
    have one : x.gain / k + 1 ≤ rate ↔ x.gain < rate * k :=
      Nat.div_lt_iff_lt_mul pos
    have rest : beats history start (x::xs) rate ↔
        x.gain < rate * k ∧ beats history start xs rate := by
      simp only [beats,List.forall_mem_cons,k]
    rw [rest,← one,← and_assoc,and_comm (a := 0 < rate),and_assoc,← ih]
    rw [threshold,if_neg zero]
    cases threshold history start xs <;> simp [Nat.max_le,k]

theorem impossible_exact : threshold history start xs = none ↔
    ∃ x ∈ xs, history.missedPeriods start x.day = 0 := by
  induction xs with
  | nil => simp [threshold]
  | cons x xs ih =>
    by_cases h : history.missedPeriods start x.day = 0
    · simp [threshold,h]
    simp [threshold,h,← ih]

theorem least_rate (n : Nat) (h : threshold history start xs = some n) :
    (0 < n ∧ beats history start xs n) ∧
    ∀ rate, 0 < rate → beats history start xs rate → n ≤ rate := by
  refine ⟨(threshold_exact _ _ _ n).mp ⟨n,h,Nat.le_refl _⟩,?_⟩
  intro r pos all
  obtain ⟨v,e,le⟩ := (threshold_exact _ _ _ r).mpr ⟨pos,all⟩
  exact Option.some.inj (h.symm.trans e) ▸ le

theorem ceiling_exact (cap : Nat) :
    (∃ r, 0 < r ∧ r ≤ cap ∧ beats history start xs r) ↔
      ∃ n, threshold history start xs = some n ∧ n ≤ cap := by
  constructor
  · rintro ⟨r,p,h,b⟩
    obtain ⟨n,e,le⟩ := (threshold_exact _ _ _ r).mpr ⟨p,b⟩
    exact ⟨n,e,Nat.le_trans le h⟩
  rintro ⟨n,e,le⟩
  obtain ⟨pos,b⟩ := (least_rate _ _ _ _ e).1
  exact ⟨n,pos,le,b⟩

end Obligations.Audit.BookCoercion
