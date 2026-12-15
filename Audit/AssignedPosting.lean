import Audit.AssignedBar

namespace Obligations.Audit.AssignedPosting
open Consistency Composition AssignedBar SetoffPostingConsistency
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : Input P I) (o : AssignedSetoff.Result P) (b : Discharge.Book String P)

def ordinary : Assessment (Discharge.Book String P × List (Setoff.Notice P)) Unit :=
  ⟨(b,[a.history.notice]),a.cut,a.knownThrough,()⟩

/-- Допускается добавить исходную обязанность по цене. Исходные проводки
должны быть теми же, что и при специальном расчёте. -/
theorem paired (run : produced a o) (same : b.records = a.history.other.records) :
    (projection b a.knownThrough o).PairedToSource b [a.history.notice] := by
  have original := AssignedBar.paired a o run
  unfold Setoff.Result.PairedToSource Setoff.sourceBook at original ⊢
  simp only [projection,same]
  exact original

/-- Точное условие переноса § 4 с обычным адресатом на результат § 6.
Проверяются все выводы модели, в том числе по обеим сторонам книги. -/
theorem ordinary_iff (run : produced a o) (same : b.records = a.history.other.records)
    (r : Setoff.Result P) (normal : Setoff.evaluate b [a.history.notice] a.knownThrough = .ok r) :
    Witness (SetoffPostingConsistency.model P) (ordinary a b) (projection b a.knownThrough o) ↔
      r.applied a.history.notice.id = o.ledger.applied a.history.notice.id := by
  have pair := paired a o b run same
  constructor
  · intro w
    have eq : 2 * r.applied a.history.notice.id = 2 * o.ledger.applied a.history.notice.id :=
      w.2 .entries a.history.notice.id _ ⟨List.Mem.head _,r,normal,rfl⟩
    omega
  · intro eq
    refine ⟨⟨pair,rfl,other_records_preserved _ _ _ pair⟩,?_⟩
    intro rule id n law
    have w := posting_witness (ordinary a b) (r := r) normal
    have amount : n = 2 * r.applied id := w.2 rule id n law
    have mem : id ∈ [a.history.notice.id] := law.1
    have ident : id = a.history.notice.id := by simpa using mem
    subst id
    exact amount.trans (congrArg (2 * ·) eq)

/-- Если обычная проверка не допускает заявление, то для совместимости
с её выводами специальный расчёт должен дать нулевую сумму. -/
theorem refused_iff (run : produced a o) (same : b.records = a.history.other.records)
    (refused : a.history.notice.permitted a.knownThrough = some false) :
    Witness (SetoffPostingConsistency.model P) (ordinary a b) (projection b a.knownThrough o) ↔
      o.ledger.applied a.history.notice.id = 0 := by
  have none := Setoff.barredNotice b _ _ refused
  cases h : Setoff.evaluate b [a.history.notice] a.knownThrough with
  | error e => simp [h,Except.map] at none
  | ok r =>
    have empty : r.entries = [] := by simpa [h,Except.map] using none
    rw [ordinary_iff a o b run same r h]
    simp [Setoff.Result.applied,empty,eq_comm]

def Combined :=
  ∃ x, Witness (AssignedBar.model P I) a x ∧ Witness (SetoffPostingConsistency.model P)
    (ordinary a b) (projection b a.knownThrough x)

theorem combined_iff (date : delivered a) (run : produced a o)
    (same : b.records = a.history.other.records) (r : Setoff.Result P)
    (normal : Setoff.evaluate b [a.history.notice] a.knownThrough = .ok r) :
    Combined a b ↔ r.applied a.history.notice.id = o.ledger.applied a.history.notice.id := by
  rw [← ordinary_iff a o b run same r normal]
  have special := (AssignedBar.witness a o date).mpr run
  constructor
  · rintro ⟨x,one,two⟩
    have eq := AssignedBar.unique a date x o one special
    subst x
    exact two
  · exact fun both => ⟨o,special,both⟩

theorem combined_when_barred (valid : domain a)
    (expired : a.history.notice.active.limitationExpired.atTime a.knownThrough = some true) :
    Combined a a.history.other := by
  obtain ⟨date,o,run⟩ := valid
  refine ⟨o,(AssignedBar.witness a o date).mpr run,?_⟩
  exact posting_witness (ordinary a a.history.other) (AssignedBar.posting a o date run expired)

end Obligations.Audit.AssignedPosting
