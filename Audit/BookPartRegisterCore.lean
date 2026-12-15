import Audit.BookTermsParts
namespace Obligations.Audit.BookPartRegister
open PartialPerformance PartialPerformanceConsistency BookTerms
open Consistency Composition
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

structure Permission where
  due : Nat
  amount : Nat
  source : PartialPerformance.Source

abbrev Policy := List Permission
def allows (p : Policy) (n k : Nat) := p.any fun x => x.due == n && x.amount == k

def rule (active : Bool) (p : Policy) : Rule311 where
  applies := active = true
  permits s o := ∃ x ∈ p, x.source = s ∧ x.due = o.due ∧ x.amount = o.offered

theorem allowsExact (p : Policy) (n k : Nat) (a : Bool) :
    allows p n k = true ↔ ∃ s, (rule a p).permits s ⟨n,k⟩ := by
  simp only [allows,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,rule]
  constructor
  · rintro ⟨x,m,e,f⟩
    exact ⟨x.source,x,m,rfl,e,f⟩
  rintro ⟨_,x,m,_,e,f⟩
  exact ⟨x,m,e,f⟩

inductive Finding where
  | outside
  | must
  | may (advised : Bool)
  deriving DecidableEq

def partOf (n k : Nat) := decide (0 < k ∧ k < n)
def evaluate (a : Bool) (p : Policy) (n k : Nat) (safe : Bool) : Finding :=
  if a && partOf n k then if allows p n k then .must else .may safe else .outside

def justified (d : Division) (r : Rule311) (o : Offer) (safe : Bool) : Finding → Prop
  | .outside => ¬ ((assessed d r).MayRefuse o ∨ (assessed d r).MustAccept o)
  | .must => (assessed d r).MustAccept o
  | .may advise => (assessed d r).MayRefuse o ∧ (advise = true ↔ advisable d r o safe)

def enabled (d : Division) (a : Bool) := decide (d = .divisible) && a

theorem evaluateExact (d : Division) (a : Bool) (p : Policy) (n k : Nat) (safe : Bool) (z : Finding) :
    justified d (rule a p) ⟨n,k⟩ safe z ↔ z = evaluate (enabled d a) p n k safe := by
  let r := rule a p
  let o : Offer := ⟨n,k⟩
  have yes : (assessed d r).MustAccept o ↔
      (enabled d a && partOf n k) = true ∧ allows p n k = true := by
    rw [(part_exact ..).1,allowsExact p n k a]
    simp [r,o,Rule311.MustAccept,rule,Offer.IsPart,enabled,partOf,and_assoc]
  have no : (assessed d r).MayRefuse o ↔
      (enabled d a && partOf n k) = true ∧ ¬ allows p n k = true := by
    rw [(part_exact ..).2,allowsExact p n k a]
    simp [r,o,Rule311.MayRefuse,rule,Offer.IsPart,enabled,partOf,and_assoc]
  change justified d r o safe z ↔ _
  cases z with
  | outside | must =>
    simp only [justified,yes,no,evaluate]
    all_goals cases (enabled d a && partOf n k) <;> cases allows p n k <;> simp
  | may b =>
    simp only [justified,advisable,no,evaluate]
    cases (enabled d a && partOf n k) <;> cases allows p n k <;> cases b <;> cases safe <;> simp

end Obligations.Audit.BookPartRegister
