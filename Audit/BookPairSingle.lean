import Audit.BookPairOrder
namespace Obligations.Audit.BookPair
open IndependentGuarantee IndependentGuarantee.Cession
open Surety (Moment)
variable {K P A : Type}

variable [DecidableEq K] [DecidableEq P]

abbrev Ticket (P : Type) := Moment × P × P
def asked (d : Deal K P) (t : Moment) : Ticket P := (t,d.fromParty,d.toParty)
def moved (m : Move K P) : Ticket P := (m.effective,m.fromParty,m.toParty)
def recorded (title : Title K P) := title.movesRev.reverse.map moved

theorem singleton [DecidableEq A] (x : A) (ys : List A) :
    accepts [x] ys = true ↔ x ∈ ys := by
  induction ys with
  | nil => simp [accepts]
  | cons y ys ih => by_cases e : x = y <;> simp [accepts,e,ih]

theorem last_mem (x y : A) (xs : List A) : x ∈ xs ++ [y] ↔ x = y ∨ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons z zs ih => simp [ih,or_left_comm]

theorem reverse_mem (x : A) (xs : List A) : x ∈ xs.reverse ↔ x ∈ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [List.reverse_cons,last_mem,ih,or_comm]

theorem one (title : Title K P) (d : Deal K P) (t : Moment) :
    accepts [asked d t] (recorded title) = true ↔ d.paired title t = true := by
  simp [singleton,recorded,List.mem_map,reverse_mem,asked,moved,Deal.paired,List.any_eq_true,and_assoc]

def authorized (d : Deal K P) (g : Terms K P) (c : AssignmentClause) (t : Moment) :=
  c = .withoutConsent ∨ (c = .withConsent ∧ d.hasConsent g.guarantor t = true)

theorem transfer (d : Deal K P) (g : Terms K P) (c : AssignmentClause) (p : P)
    (h : MainHistory K P) (t : Moment) (title : Title K P)
    (ok : h.atTime g t = .ok title) :
    d.assess g c p h t = .ok .transferred ↔
      d.instrument = g.id ∧ d.fromParty = p ∧ d.fromParty ≠ d.toParty ∧
      d.toParty ≠ g.guarantor ∧ d.toParty ≠ g.principal ∧ authorized d g c t ∧
      accepts [asked d t] (recorded title) = true := by
  rw [one]
  by_cases i : d.instrument = g.id
  case neg => simp [Deal.assess,i]
  by_cases f : d.fromParty = p
  case neg => simp [Deal.assess,i,f]
  by_cases ne : d.fromParty = d.toParty
  case pos => subst p; simp [Deal.assess,i,ne]
  subst p
  cases c <;> cases a : d.hasConsent g.guarantor t <;> cases b : d.paired title t <;>
    cases w : d.conditionalOnPermission <;>
    simp [Deal.assess,Deal.underClause,authorized,ok,i,ne,a,b,w]

end Obligations.Audit.BookPair
