import GuardLinks

namespace Whole
set_option autoImplicit false
set_option maxHeartbeats 5000000

/-- На любом допущенном векторе достаточно проверить только две стороны
отношения. Непустота следует из построения версий и покрытия. -/
theorem two_checks {form : Form} {v : Row} {a : Rule}
    (h : prepare form v = .ok a) (s : Sheet) :
    accepts (prepare form v) s = true ↔ Supported a s ∧ Complete a s := by
  rw [h,accepts,valid_iff,and_iff_right (prepared_regular h).1]

/-- Одна и та же область фактов допускает ровно один набор строк.
Отсутствие строки из этого набора или наличие посторонней достаточно
для отказа независимо от совпадения денежных проекций. -/
theorem test_relative_to_any_valid {form : Form} {v : Row} {a : Rule}
    (h : prepare form v = .ok a) {s : Sheet} (hs : accepts (prepare form v) s = true)
    (t : Sheet) : accepts (prepare form v) t = true ↔ ∀ r, r ∈ s ↔ r ∈ t := by
  rw [h,accepts] at hs ⊢
  exact ⟨fun ht => ((prepared_regular h).unique hs ht).1,fun eq => (membership a s t eq).mp hs⟩

/-- Наблюдаемый ответ сохраняется и при перестановке, и при любом
изменении числа повторений без изменения множества строк. -/
theorem presentation (form : Form) (v : Row) (s t : Sheet) (eq : ∀ r, r ∈ s ↔ r ∈ t) :
    accepts (prepare form v) s = accepts (prepare form v) t ∧
    answer (prepare form v) s = answer (prepare form v) t := by
  cases hp : prepare form v with
  | error e => exact ⟨rfl,rfl⟩
  | ok a =>
    have equiv := membership a s t eq
    have reg := prepared_regular hp
    cases hs : valid a s with
    | true =>
      have ht := equiv.mp hs
      exact ⟨hs.trans ht.symm,by simpa [answer,hs,ht] using (reg.unique hs ht).2⟩
    | false =>
      have ht : valid a t = false := by
        cases e : valid a t with
        | false => rfl
        | true => exact (equiv.mpr e).symm.trans hs
      exact ⟨hs.trans ht.symm, by simp [answer,hs,ht]⟩

theorem common_of_accepted {form : Form} {v : Row} {a : Rule}
    (h : prepare form v = .ok a) {s : Sheet} (hs : accepts (prepare form v) s = true)
    (u : Nat) : answer (prepare form v) s = some u ↔
    ∀ b ∈ a.branches, ∀ r, a.fits b r = true → a.see r = some u := by
  rw [h,accepts] at hs
  rw [h,answer_iff a s u (prepared_regular h).2.2,and_iff_right hs]

theorem interest_boundary (p : Nat) (bound : p ≤ 100) :
    let f : Interest := ⟨true,none,3,p⟩
    Total f.rule ↔ p = 0 ∨ p = 100 := by
  dsimp only
  rw [← Interest.possible ⟨true,none,3,p⟩ bound]
  simp [Interest.integral,Interest.increment,Interest.versions]
  omega

/-- При неизвестности предпринимательского статуса не выдаём ответ 200
по единственной предъявленной строке. -/
theorem interest_open (s : Sheet) :
    answer (charge 1 2 3 0) s = none := by
  let f : Interest := ⟨true,none,3,0⟩
  have h : charge 1 2 3 0 = .ok f.rule := rfl
  rw [h]
  have one := (Interest.regular f (by decide) (by decide)).2.2
  cases e : answer (.ok f.rule) s with
  | none => rfl
  | some n =>
    have a := ((answer_iff f.rule s n one).mp e).2
    have u : some 200 = some n := a false (by decide) [2,200,200] rfl
    have w : some 201 = some n := a true (by decide) [2,201,201] rfl
    exact False.elim ((by decide : (some 200 : Option Nat) ≠ some 201) (u.trans w.symm))

/-- В допустимом календаре отсутствие актива на дату оценки
уже само по себе исключает зачёт. -/
theorem horizon_block (t : Transfer) {a : Rule} (h : t.prepare = .ok a)
    (future : t.asOf < t.opens) : t.barred = true ∧ t.available = false := by
  unfold Transfer.prepare at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i past
  simp at past
  have later : t.declaration < t.opens := by omega
  simp [Transfer.barred,Transfer.available,later,Nat.not_le.mpr future]
end Whole
