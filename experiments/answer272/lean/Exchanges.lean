import Narrow
import ScopeProof

/-! Законы переноса уже предъявленного документа. Используются только
при анализе результатов. Сам допуск вычисляется по уравнениям дела. -/
namespace Ledger.Exchange
open Ledger.Narrow
set_option autoImplicit false

/-- На стороне получателя существует принятый документ. Все предложения,
включая предложения с другим порядком или повтором альтернатив, покрыты
одной эквивалентностью. -/
theorem replacement (g : Gate) (s t : Sheet) (ok : accepts g s = true) :
    accepts g t = true ↔ ∀ r, r ∈ t ↔ r ∈ s := by
  cases g with
  | stop => contradiction
  | ready m q b =>
    change valid m s = true at ok
    change valid m t = true ↔ _
    simp only [criterion,Exact,show ∀ r, r ∈ s ↔ Licensed m r from (criterion ..).mp ok]

theorem retained (g : Gate) (s t : Sheet) (ok : accepts g s = true) :
    answer g t = some (byFacts g) ↔ ∀ r, r ∈ t ↔ r ∈ s := by
  rw [← replacement g s t ok]
  constructor
  · intro h
    cases ht : accepts g t with
    | true => rfl
    | false =>
      have none := (rejection_is_separate g t).mpr ht
      rw [none] at h
      contradiction
  · exact agrees_with_facts g t

/-- Принятие в одном деле и применимость во втором. Вторая процедура
не обязана брать из первой ни вопрос, ни известные сведения. -/
theorem exchange (m n : Menu) (f q : Ask) (a b : Bool) (t : Sheet)
    (given : accepts (.ready n f b) t = true) :
    accepts (.ready m q a) t = true ↔ (∀ r, Licensed n r ↔ Licensed m r) := by
  change valid n t = true at given
  change valid m t = true ↔ _
  simp only [criterion,Exact,show ∀ r, r ∈ t ↔ Licensed n r from (criterion ..).mp given]

theorem backed_iff (m : Menu) (s : Sheet) :
    backed m s = true ↔ ∀ r ∈ s, Licensed m r := by
  simp only [backed,branch,List.all_eq_true,List.any_eq_true,Licensed]

theorem covers_iff (m : Menu) (s : Sheet) :
    covers m s = true ↔ ∀ r, Licensed m r → r ∈ s := by
  simp only [covers,List.all_eq_true,List.any_eq_true]
  constructor
  · rintro h r ⟨p,hp,f⟩
    obtain ⟨x,hx,b⟩ := h p hp
    rw [(fits_iff ..).mp f,← (fits_iff ..).mp b]
    exact hx
  · intro h p hp
    have e : fits p (solution p) = true := (fits_iff ..).mpr rfl
    exact ⟨_,h _ ⟨p,hp,e⟩,e⟩

theorem both_defects (m : Menu) (q : Ask) (b : Bool) (s : Sheet)
    (extra : ∃ r ∈ s, ¬ Licensed m r) (absent : ∃ r, Licensed m r ∧ r ∉ s) :
    status (.ready m q b) s = 4 := by
  obtain ⟨x,xs,hx⟩ := extra
  obtain ⟨y,hy,ys⟩ := absent
  have a : backed m s ≠ true := fun h => hx ((backed_iff ..).mp h x xs)
  have c : covers m s ≠ true := fun h => ys ((covers_iff ..).mp h y hy)
  have h : s.isEmpty = false := by cases s with
    | nil => contradiction
    | cons => rfl
  simp [status,a,c,h]

/-- Независимая проверка каждой части пары. При наличии конкретного
ответа для дела достаточно одной несовместимой графы любой строки,
даже если все остальные значения верны. -/
theorem either_part (g : Gate) (s t : Sheet) (cols : Row) (a b : Nat)
    (obs : ∀ u r, answer g u = some (.value (.pair a b)) → r ∈ u →
       cols.map (fun i => r.get? i) = [some a,some b])
    (assigned : answer g s = some (.value (.pair a b)))
    (defective : ∃ r ∈ t, cols.map (fun i => r.get? i) ≠ [some a,some b]) :
    accepts g t = false := by
  cases ht : accepts g t
  · rfl
  exfalso
  have hs : accepts g s = true := by
    cases h : accepts g s with
    | true => rfl
    | false =>
      rw [(rejection_is_separate ..).mpr h] at assigned
      contradiction
  obtain ⟨r,h,err⟩ := defective
  exact err (obs t r ((agrees_with_facts _ _ ht).trans
    ((agrees_with_facts _ _ hs).symm.trans assigned)) h)

theorem for_form (k : Guard) (axes : Sheet) (check : Audit.Boundary)
    (width : Nat) (i j : Nat)
    (cert : Audit.Certified k axes check width [i,j])
    (v : Facts) (scope : grid axes v = true) (s t : Sheet) (a b : Nat)
    (answerHere : answer (k v) s = some (.value (.pair a b)))
    (bad : ∃ r ∈ t, r.get? i ≠ some a ∨ r.get? j ≠ some b) :
    accepts (k v) t = false := by
  apply either_part (k v) s t [i,j] a b _ answerHere
  · obtain ⟨r,h,hr⟩ := bad
    refine ⟨r,h,?_⟩
    intro eq
    have l : r.get? i = some a := by exact (List.cons.inj eq).1
    have r' : r.get? j = some b := by exact (List.cons.inj (List.cons.inj eq).2).1
    exact hr.elim (fun e => e l) (fun e => e r')
  · intro u r hu hr
    exact (((cert.2.2 v scope).2.2.2 u (.pair a b) hu).2 r hr).symm

end Ledger.Exchange
