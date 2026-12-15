import Audit.BookPartRegisterTrace
namespace Obligations.Audit.BookPartRegister
open PartialPerformance PartialPerformanceConsistency BookTerms
open Consistency Composition
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

def covers (n : Nat) (p q : Policy) :=
  p.all fun x => !(decide (x.due ≤ n) && partOf x.due x.amount) || allows q x.due x.amount

theorem coversExact (n : Nat) (p q : Policy) :
    covers n p q = true ↔
    ∀ m k, m ≤ n → partOf m k = true → allows p m k = true → allows q m k = true := by
  simp only [covers,List.all_eq_true]
  constructor
  · intro all m k le part ok
    obtain ⟨x,mem,he,hk⟩ := (show ∃ x ∈ p, x.due = m ∧ x.amount = k by
      simpa only [allows,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] using ok)
    simpa [he,hk,le,part] using all x mem
  intro h x mem
  by_cases a : x.due ≤ n
  · cases b : partOf x.due x.amount
    · simp [b]
    have yes : allows p x.due x.amount = true := by
      simp only [allows,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
      exact ⟨x,mem,rfl,rfl⟩
    simp [h _ _ a b yes]
  simp [a]

def matchesAll (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy) :=
  decide (n < 2) || (a == b && (!a || (covers n p q && covers n q p)))

def sameAt (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy) :=
  ∀ m, m ≤ n → ∀ k safe, evaluate a p m k safe = evaluate b q m k safe

theorem matchesExact (n : Nat) (a : Bool) (p : Policy) (b : Bool) (q : Policy) :
    matchesAll n a p b q = true ↔ sameAt n a p b q := by
  simp only [matchesAll,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    coversExact,Bool.not_eq_true]
  constructor
  · intro h m le k safe
    by_cases part : partOf m k = true
    · have two : ¬ n < 2 := by simp [partOf] at part; omega
      obtain ⟨rfl,off|⟨l,r⟩⟩ := h.resolve_left two
      · cases a <;> simp_all [evaluate]
      have e : allows p m k = allows q m k := by
        cases x : allows p m k <;> cases y : allows q m k <;> try rfl
        · have := r m k le part y
          rw [x] at this
          contradiction
        have := l m k le part x
        rw [y] at this
        contradiction
      simp [evaluate,e]
    simp [evaluate,part]
  intro h
  by_cases small : n < 2
  · exact .inl small
  right
  have e := h 2 (by omega) 1 false
  have ab : a = b := by
    cases a <;> cases b <;> cases i : allows p 2 1 <;> cases j : allows q 2 1 <;>
      simp [evaluate,partOf,i,j] at e ⊢
  subst b
  refine ⟨rfl,?_⟩
  cases a with
  | false => exact .inl rfl
  | true =>
    right
    have eq (m k : Nat) (le : m ≤ n) (u : partOf m k = true) : allows p m k = allows q m k := by
      have t := h m le k false
      cases i : allows p m k <;> cases j : allows q m k <;> simp [evaluate,u,i,j] at t ⊢
    exact ⟨fun m k le u v => (eq m k le u).symm.trans v,fun m k le u v => (eq m k le u).trans v⟩

end Obligations.Audit.BookPartRegister
