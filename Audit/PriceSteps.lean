import Obligations.TransferredPrincipal
import Audit.ConfirmedCoverage

namespace Obligations.Audit.PriceSteps
open ClaimTransfer Delay
open Surety (Moment)
open Subsidiary (Portion)
variable {P : Type} (c : Case String P) (cut : Moment) (scope : Subsidiary.Portion)

def cumulative (leg : PriceLeg) (n u : Nat) :=
  ((PricePoint.mk leg "" ⟨0,0⟩ n).span scope 0).has u = true

def hit (s : PriceCursor P) (u : Nat) :=
  ∃ e ∈ s.ends, c.confirmedAt cut cut .atEvent e ∧ e.part.has u = true

def sound (s : PriceCursor P) :=
  ∀ leg u, leg ≠ .identity → cumulative scope leg (s.last leg) u → hit c cut s u

def visible (x : PricePoint) := x.leg = .identity ∨ cut.before x.time = false

private theorem delta (x : PricePoint) (n u : Nat) :
    ((x.span scope n).has u = true → cumulative scope x.leg x.amount u) ∧
    (cumulative scope x.leg x.amount u → (x.span scope n).has u = true ∨
       (x.leg ≠ .identity ∧ cumulative scope x.leg n u)) := by
  rcases x with ⟨leg,id,t,a⟩
  cases leg <;> simp [cumulative,PricePoint.span,Portion.has] <;> omega

private theorem step (s : PriceCursor P) (x : PricePoint) (u : Nat) :
    hit c cut (s.advance c.schedule.ref scope x) u ↔ hit c cut s u ∨
      (cut.before x.time = false ∧ (x.span scope (s.last x.leg)).has u = true) := by
  unfold hit
  dsimp only [PriceCursor.advance]
  by_cases post : (if x.leg = .identity then decide (0 < x.amount) else
      decide ((x.span scope (s.last x.leg)).lo < (x.span scope (s.last x.leg)).hi)) = true
  · rw [if_pos post]
    simp [List.mem_cons,or_and_right,exists_or,Case.confirmedAt,Side.reached,
      Statutory.Evidence.atTime,or_comm]
    <;> cases h : cut.before x.time <;> simp [h]
  · rw [if_neg post]
    have empty : (x.span scope (s.last x.leg)).has u ≠ true := by
      rcases x with ⟨leg,id,t,a⟩
      cases leg <;> simp [PricePoint.span,Portion.has] at post ⊢ <;> omega
    simp only [empty, and_false, or_false]

private theorem extend (s : PriceCursor P) (x : PricePoint) (ok : sound c cut scope s) (u : Nat) :
    hit c cut (s.advance c.schedule.ref scope x) u ↔ hit c cut s u ∨
      (cut.before x.time = false ∧ cumulative scope x.leg x.amount u) := by
  rw [step]
  have h := delta scope x (s.last x.leg) u
  constructor
  · exact Or.imp id fun a => ⟨a.1,h.1 a.2⟩
  · rintro (a | ⟨v,p⟩)
    · exact .inl a
    rcases h.2 p with d | ⟨ne,b⟩
    · exact .inr ⟨v,d⟩
    exact .inl (ok _ _ ne b)

private theorem preserve (s : PriceCursor P) (x : PricePoint) (ok : sound c cut scope s)
    (v : visible cut x) : sound c cut scope (s.advance c.schedule.ref scope x) := by
  intro leg u ne p
  rw [extend c cut scope s x ok]
  by_cases eq : leg = x.leg
  · subst leg
    exact .inr ⟨v.resolve_left ne,by simpa [PriceCursor.advance] using p⟩
  exact .inl (ok leg u ne (by simpa [PriceCursor.advance,eq] using p))

theorem fold (xs : List PricePoint) (s : PriceCursor P) (ok : sound c cut scope s)
    (v : ∀ x ∈ xs, visible cut x) (u : Nat) :
    hit c cut (xs.foldl (PriceCursor.advance c.schedule.ref scope) s) u ↔ hit c cut s u ∨
      ∃ x ∈ xs, cut.before x.time = false ∧ cumulative scope x.leg x.amount u := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (preserve c cut scope s x ok (v x (by simp)))
      (fun y m => v y (List.mem_cons_of_mem _ m)),extend c cut scope s x ok]
    simp [or_assoc]

theorem initial (xs : List PricePoint) (v : ∀ x ∈ xs, visible cut x) (u : Nat) :
    hit c cut (xs.foldl (PriceCursor.advance c.schedule.ref scope) {}) u ↔
      ∃ x ∈ xs, cut.before x.time = false ∧ cumulative scope x.leg x.amount u := by
  have ok : sound c cut scope {} := by
    intro leg u ne p
    cases leg <;> simp [cumulative,PricePoint.span,Portion.has] at p <;> omega
  rw [fold c cut scope xs _ ok v]
  simp [hit]

end Obligations.Audit.PriceSteps
