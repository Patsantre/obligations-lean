import Audit.BookOrderDecision
namespace Obligations.Audit.BookFill.Sales.Timed.OrderAudit
open Consistency Composition BookReadings BookChronology Identity Events Surety Origin
variable {P I K : Type} [DecidableEq P]

variable [DecidableEq K] (obs : I → Observation K) (ids : List I) (k : K) (b : Bool)

def can := (search obs ids).any fun g => decide (g k = b)

theorem can_exact (used : k ∈ variables obs ids) :
    can obs ids k b = true ↔ ∃ f, (∀ i ∈ ids, accepts (obs i) f) ∧ f k = b := by
  simp only [can,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨g,m,e⟩
    exact ⟨g,((found ..).mp m).2,e⟩
  rintro ⟨f,fit,value⟩
  obtain ⟨g,m,h⟩ := represented _ _ f fit
  exact ⟨g,m,(h k used).trans value⟩

inductive Status where
  | conflict | unrelated | before | after | both
  deriving DecidableEq, Repr

def status :=
  if passes obs ids then
    if k ∈ variables obs ids then
      if can obs ids k true then
        if can obs ids k false then Status.both else .before
      else .after
    else .unrelated
  else .conflict

theorem forced (used : k ∈ variables obs ids) (fit : passes obs ids = true) :
    (status obs ids k = .before ↔ ∀ f, (∀ i ∈ ids, accepts (obs i) f) → f k = true) ∧
    (status obs ids k = .after ↔ ∀ f, (∀ i ∈ ids, accepts (obs i) f) → f k = false) ∧
    (status obs ids k = .both ↔ ∀ b, ∃ f, (∀ i ∈ ids, accepts (obs i) f) ∧ f k = b) := by
  have one (b : Bool) : (∀ f, (∀ i ∈ ids, accepts (obs i) f) → f k = b) ↔
      can obs ids k (!b) ≠ true := by
    rw [Ne,can_exact _ _ _ _ used]
    constructor
    · rintro h ⟨f,m,e⟩
      rw [h f m] at e
      cases b <;> contradiction
    intro no f m
    cases b <;> cases h : f k <;> first | rfl | exact (no ⟨f,m,h⟩).elim
  obtain ⟨f,w⟩ := (passes_exact ..).mp fit
  have avail := (can_exact obs ids k (f k) used).mpr ⟨f,w,rfl⟩
  rw [one true,one false]
  simp only [← can_exact obs ids k _ used]
  have both (p : Bool → Prop) : (∀ b, p b) ↔ p false ∧ p true :=
    ⟨fun h => ⟨h false,h true⟩,by rintro ⟨l,r⟩ (_|_); exact l; exact r⟩
  cases a : can obs ids k true <;> cases d : can obs ids k false
  all_goals simp [status,fit,used,a,d,both]
  cases e : f k <;> simp [e,a,d] at avail
end Obligations.Audit.BookFill.Sales.Timed.OrderAudit
