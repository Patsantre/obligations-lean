import Audit.BookOrderPeel
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

theorem earliest (r : Relation) (ok : Linear r) (x : Edge) (xs : List Edge) :
    ∃ a ∈ x::xs, ∀ b ∈ x::xs, r (b.1,a.1) = false := by
  induction xs generalizing x with
  | nil => exact ⟨x,.head _,by simp [ok.irrefl]⟩
  | cons y ys ih =>
    obtain ⟨a,m,none⟩ := ih y
    cases e : r (x.1,a.1) with
    | false =>
      refine ⟨a,.tail _ m,?_⟩
      intro b h
      rcases List.mem_cons.mp h with eq|tail
      · exact eq.symm ▸ e
      exact none b tail
    | true =>
      refine ⟨x,.head _,?_⟩
      intro b h
      rcases List.mem_cons.mp h with eq|tail
      · subst b; exact ok.irrefl _
      cases z : r (b.1,x.1) with
      | false => rfl
      | true =>
        have bad := ok.trans _ _ _ z e
        rw [none b tail] at bad
        contradiction

theorem shrink (p : Edge → Bool) (xs : List Edge) :
    (xs.filter p).length ≤ xs.length ∧
    ∀ x ∈ xs, p x = false → (xs.filter p).length < xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.filter_cons]
    have len := ih.1
    split
    · rename_i h
      refine ⟨Nat.succ_le_succ len,?_⟩
      intro x m off
      rcases List.mem_cons.mp m with eq|tail
      · subst x; rw [h] at off; contradiction
      exact Nat.succ_lt_succ (ih.2 x tail off)
    simp only [List.length_cons]
    exact ⟨by omega,fun _ _ _ => by omega⟩

theorem decrease (r : Relation) (ok : Linear r) (x : Edge) (xs : List Edge)
    (h : respects r (x::xs)) : (peel (x::xs)).length < (x::xs).length := by
  obtain ⟨a,m,none⟩ := earliest r ok x xs
  apply (shrink _ _).2 a m
  change incoming (x::xs) a.1 = false
  cases eq : incoming (x::xs) a.1 with
  | false => rfl
  | true =>
    obtain ⟨b,t,matchB⟩ := List.any_eq_true.mp eq
    have same : b.2 = a.1 := of_decide_eq_true matchB
    have bad : r (b.1,a.1) = true := by rw [← same]; exact h b t
    rw [none b t] at bad
    contradiction

theorem complete (n : Nat) (es : List Edge) (size : es.length ≤ n)
    (r : Relation) (ok : Linear r) (h : respects r es) :
    ∃ g, schedule n es = some g := by
  induction n generalizing es with
  | zero =>
    cases es with
    | nil => exact ⟨_,rfl⟩
    | cons => simp at size
  | succ n ih =>
    cases es with
    | nil => exact ⟨_,rfl⟩
    | cons x xs =>
      have lt := decrease r ok x xs h
      obtain ⟨g,e⟩ := ih (peel (x::xs)) (by omega)
        (fun b m => h b (List.mem_filter.mp m).1)
      rw [schedule,e]
      exact ⟨_,rfl⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
