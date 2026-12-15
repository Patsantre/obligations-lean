import Audit.BookPromiseIdentity
namespace Obligations.Audit.BookPromise
open IndependentGuarantee
variable {K P : Type}

structure RequestLine where
  day : Nat
  paid : Nat
  same : Nat
  requested : Nat
  expected : Nat

def project (q : Quantity K) (l : RequestLine) : Observation K :=
  ⟨.atMost (l.requested-l.same) (.subtract q (.fixed l.paid)),l.day,l.expected⟩

theorem on_demand (q : Quantity K) (r : Feed K) (l : RequestLine) (x : Nat) :
    (project q l).rule.eval (fill r x) l.day = some l.expected ↔
      (netExposure (value r l.day x q) l.paid l.same l.requested).onDemand = l.expected := by
  rw [evaluates]
  simp [project,value,netExposure,Nat.min_comm]

structure Comparison where
  formula : Quantity String
  source : Feed String
  requests : List RequestLine

open BookFill BookFill.ChargeTests Consistency Composition
open BookCashBankTests (L over snd2)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => guarantee String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
local notation "H" => guaranteeSource (L over) "кандидат" snd2.review (snd2.suspension.get (by rfl))
variable (y : Block.values J)

def variant (s : Comparison) :=
  {BookBank.document (L over) with quantity := some s.formula}

def agreesWith (s : Comparison) :=
  independent (variant s) ∧
  ∃ x, s.formula.eval (fill s.source x) (BookBank.cut (L over)).day = (y .call).1 ∧
    ∀ o ∈ s.requests, (netExposure (value s.source o.day x s.formula) o.paid o.same o.requested).onDemand =
      o.expected

def readings (s : Comparison) : List (Observation String) :=
  ⟨s.formula,14,400⟩ :: s.requests.map (project s.formula)

theorem comparison_iff (h : Block.solved T BookReadings.sarbash J H y)
    (s : Comparison) : agreesWith y s ↔ solutions s.source (readings s) ≠ [] := by
  have observed : (y .call).1 = some 400 := (h .call).1.1
  have doc : independent (variant s) := by
    refine ⟨{BookBank.terms (L over) with quantity := s.formula},?_⟩
    rfl
  unfold agreesWith
  rw [and_iff_right doc,observed,← exists_iff]
  apply exists_congr
  intro x
  have day : (BookBank.cut (L over)).day = 14 := rfl
  rw [day]
  constructor
  · rintro ⟨a,b⟩ o m
    rcases List.mem_cons.mp m with e|e
    · subst o; exact a
    obtain ⟨l,u,rfl⟩ := List.mem_map.mp e
    exact (on_demand ..).mpr (b l u)
  intro z
  exact ⟨z _ (List.mem_cons.mpr (Or.inl rfl)),fun o m =>
    (on_demand ..).mp (z _ (List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨o,m,rfl⟩))))⟩

end Obligations.Audit.BookPromise
