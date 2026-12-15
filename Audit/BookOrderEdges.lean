import Audit.BookOrderComplete
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]
namespace Timeline

def orient (f : Relation) (x : Edge) := if f x then x else (x.2,x.1)

def requests (ks : List Edge) (f : Relation) :=
  (ks.filter (fun x => decide (x.1.1 = x.2.1 ∧ x.1 ≠ x.2))).map (orient f)

def stamped (x : Edge) := x.1.1.before x.2.1

def possible (ks : List Edge) (f : Relation) :=
  ks.all (fun x => decide ((x.1.1 ≠ x.2.1 ∨ x.1 = x.2) → f x = stamped x)) &&
    (schedule (requests ks f).length (requests ks f)).isSome

theorem earlier (a b : Moment) (h : a ≠ b) (late : a.before b ≠ true) :
    b.before a = true := by
  cases a; cases b
  simp only [Moment.before,Ne,Moment.mk.injEq,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

theorem fixed {r : Relation} (ok : chronological r) (x : Edge)
    (e : x.1.1 ≠ x.2.1 ∨ x.1 = x.2) : r x = stamped x := by
  obtain ⟨a,b⟩ := x
  change a.1 ≠ b.1 ∨ a = b at e
  rcases e with ne|eq
  · cases t : stamped (a,b) with
    | true => exact ok.2 _ t
    | false =>
      exact reverse ok.1 _ _ (ok.2 (b,a) (earlier _ _ ne (by
        change stamped (a,b) ≠ true; simp [t])))
  subst b
  simp [ok.1.irrefl,stamped,Moment.before]

theorem agrees (ks : List Edge) (f r : Relation) (ok : chronological r)
    (matchesAll : ∀ x ∈ ks, r x = f x) : possible ks f = true := by
  have fit : respects r (requests ks f) := by
    intro x h
    obtain ⟨⟨a,b⟩,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨mem,valid⟩ := List.mem_filter.mp m
    have ne : a ≠ b := (of_decide_eq_true valid).2
    rw [orient,← matchesAll _ mem]
    split
    · assumption
    exact (ok.1.total a b ne).resolve_left (by assumption)
  obtain ⟨g,h⟩ := complete _ _ (Nat.le_refl _) r ok.1 fit
  rw [possible,Bool.and_eq_true]
  exact ⟨List.all_eq_true.mpr fun x m =>
    decide_eq_true (fun e => (matchesAll x m).symm.trans (fixed ok x e)),by rw [h]; rfl⟩
end Timeline
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
