import Audit.BookCoincideBalance
namespace Obligations.Audit.BookCoincide
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 512
open BookParties ClaimTransfer ClaimTransfer.Statutory
open Surety (Moment)
variable {K P I A : Type}
open Confusion

theorem joined (xs ys : List (Obligation P A)) (x : Obligation P A) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs <;> simp_all [or_assoc]

theorem merge (xs ys : List (Obligation P A)) :
    faithful (xs ++ ys) ↔ faithful xs ∧ faithful ys := by
  simp only [faith_iff,outward,joined]
  constructor
  · exact fun h => ⟨fun x m => h x (.inl m),fun x m => h x (.inr m)⟩
  exact fun ⟨l,r⟩ x m => m.elim (l _) (r _)

theorem rights (xs ys : List (Obligation P A)) (q : Query P A) :
    exactRights (xs ++ ys) q ↔ exactRights xs q ∨ exactRights ys q := by
  simp only [exactRights,joined]
  constructor
  · rintro ⟨x,m,h⟩
    exact m.elim (fun t => .inl ⟨x,t,h⟩) (fun t => .inr ⟨x,t,h⟩)
  rintro (⟨x,t,h⟩|⟨x,t,h⟩)
  · exact ⟨x,.inl t,h⟩
  exact ⟨x,.inr t,h⟩

def duties (o : BondPosition P) := o.againstIssuer.toList ++ o.againstSurety.toList

theorem from_bond (o : BondPosition P) : faithful (duties o) ↔ BookBond.separate o := by
  rw [duties,merge,faith_iff,faith_iff]
  have eq (v : Option (Obligation P Nat)) (x : Obligation P Nat) :
      x ∈ v.toList ↔ v = some x := by cases v <;> simp [Option.toList,eq_comm]
  simp only [outward,eq]
  constructor
  · rintro ⟨l,r⟩ k
    cases k
    · exact l
    exact r
  exact fun h => ⟨h .issuer,h .security⟩

theorem combined [DecidableEq P] (o : BondPosition P) (payer : P) (arrears : Death.Arrears P)
    (out : UnionResult P) (xs : List (Obligation P Nat)) :
    faithful (duties o ++ payable payer arrears ++ (disclosed out).map translate ++ xs) ↔
    BookBond.separate o ∧ faithful xs := by
  simp only [merge,from_bond,safe,(presented out).1,and_true]

end Obligations.Audit.BookCoincide
