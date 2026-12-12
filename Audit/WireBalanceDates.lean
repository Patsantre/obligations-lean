import Audit.WireTransferParagraphs

namespace Obligations.Audit.WireBalanceDates
open BankPayment DesignatedPayment PaymentAllocation PaymentComponents Consistency WireConsistency

variable {s : Sales K P I} [DecidableEq K] [DecidableEq B]

/-- Реконструкция по выписке. Между двумя срезами нет иных проводок,
сравнивается полная сумма долга по выбранному договору. -/
def reduction (h : History s B L) (cut : Nat) (day : Option Nat) : Nat :=
  (h.opening.debt h.side).total - (balances h cut day).1.total

theorem reduction_exact (h : History s B L) (cut : Nat) (day : Option Nat) :
    reduction h cut day = if day.any (fun d => d ≤ cut) then
      min h.amount (h.opening.debt h.side).total else 0 := by
  cases day with
  | none => simp [reduction,balances,Option.any]
  | some d =>
    by_cases vis : d ≤ cut
    · have eq := settlementConserves (h.opening.debt h.side) h.amount (h.opening.charges h.side).priority
      rw [(lastInLine ..).2] at eq
      simp [reduction,balances,Option.any,vis]
      omega
    · simp [reduction,balances,Option.any,vis]

theorem decrease_iff (h : History s B L) (cut : Nat) (day : Option Nat) :
    0 < reduction h cut day ↔ 0 < h.amount ∧ 0 < (h.opening.debt h.side).total ∧
      ∃ d, day = some d ∧ d ≤ cut := by
  rw [reduction_exact]
  cases day with
  | none => simp [Option.any]
  | some d => by_cases vis : d ≤ cut <;> simp [Option.any,vis] <;> omega

/-- Последний неизменившийся остаток и первый уменьшившийся ограничивают
дату исполнения, включая случай перерыва в наблюдениях. -/
theorem between_cuts (h : History s B L) (lo hi : Nat) (day : Option Nat) :
    reduction h lo day = 0 ∧ 0 < reduction h hi day ↔
      0 < h.amount ∧ 0 < (h.opening.debt h.side).total ∧
      ∃ d, day = some d ∧ lo < d ∧ d ≤ hi := by
  constructor
  · rintro ⟨before,afterwards⟩
    obtain ⟨cash,debt,d,rfl,vis⟩ := (decrease_iff ..).mp afterwards
    refine ⟨cash,debt,d,rfl,?_,vis⟩
    by_cases le : d ≤ lo
    · have pos := (decrease_iff h lo (some d)).mpr ⟨cash,debt,d,rfl,le⟩
      omega
    · omega
  · rintro ⟨cash,debt,d,rfl,early,late⟩
    exact ⟨by simp [reduction_exact,Option.any,Nat.not_le_of_lt early],
      (decrease_iff ..).mpr ⟨cash,debt,d,rfl,late⟩⟩

/-- Полная история остатков определяет день проводки ровно в тех случаях,
когда платёж мог уменьшить долг; при нулевом эффекте все даты эквивалентны. -/
theorem indistinguishable (h : History s B L) (x y : Option Nat) :
    (∀ cut, reduction h cut x = reduction h cut y) ↔
      x = y ∨ h.amount = 0 ∨ (h.opening.debt h.side).total = 0 := by
  constructor
  · intro eq
    by_cases cash : h.amount = 0
    · exact Or.inr (Or.inl cash)
    by_cases debt : (h.opening.debt h.side).total = 0
    · exact Or.inr (Or.inr debt)
    have seen (cut) : (∃ d, x = some d ∧ d ≤ cut) ↔ ∃ d, y = some d ∧ d ≤ cut := by
      have transfer := eq cut
      have left := decrease_iff h cut x
      have right := decrease_iff h cut y
      simp [Nat.pos_of_ne_zero cash,Nat.pos_of_ne_zero debt] at left right
      rw [← left,← right,transfer]
    left
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b => simpa using (seen b).mpr ⟨b,rfl,Nat.le_refl _⟩
    | some a =>
      cases y with
      | none => simpa using (seen a).mp ⟨a,rfl,Nat.le_refl _⟩
      | some b =>
        have ab := (seen a).mp ⟨a,rfl,Nat.le_refl _⟩
        have ba := (seen b).mpr ⟨b,rfl,Nat.le_refl _⟩
        simp at ab ba
        exact congrArg some (Nat.le_antisymm ba ab)
  · rintro (rfl | cash | debt) cut
    · rfl
    · simp [reduction_exact,cash]
    · simp [reduction_exact,debt]

/-- Две ведомости по одному переводу и одной трактовке. Положительное
наблюдение требует наличия ответа источника об остатках на обоих срезах. -/
def observed (h : History s B L) (o : Outcome L) : Option Nat :=
  o.debts.map fun debts => (h.opening.debt h.side).total - debts.1.total

theorem observed_window (h : History s B L) (r : Reading) (lo hi known : Surety.Moment)
    (early late : Outcome L)
    (w₁ : Composition.Witness bank ⟨h,lo,known,r⟩ early)
    (w₂ : Composition.Witness bank ⟨h,hi,known,r⟩ late) :
    (observed h early = some 0 ∧ ∃ n, observed h late = some n ∧ 0 < n) ↔
      0 < h.amount ∧ 0 < (h.opening.debt h.side).total ∧
      ∃ d, legalDay h.wire r = some (some d) ∧ lo.day < d ∧ d ≤ hi.day := by
  have one : early.debts = (legalDay h.wire r).map (balances h lo.day) :=
    w₁.1.2.1 ▸ w₁.1.2.2
  have two : late.debts = (legalDay h.wire r).map (balances h hi.day) :=
    w₂.1.2.1 ▸ w₂.1.2.2
  cases date : legalDay h.wire r with
  | none => simp [observed,one,two,date]
  | some day =>
    simpa [observed,one,two,date,reduction] using between_cuts h lo.day hi.day day

end Obligations.Audit.WireBalanceDates
