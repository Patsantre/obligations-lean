import Audit.BookSynallagmaRefusal
namespace Obligations.Audit.BookSynallagma
open PerformanceTerm ReciprocalPerformance
variable {P A : Type} (s : Exchange P A) (t : Terms) (j : Journal) (day : Nat)

open BookFill BookFill.ChargeTests Consistency Composition
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "J" => exchangeBlock String
local notation "T" => BookReadings.Terms.mk none IndependentGuarantee.AssignmentClause.prohibited
variable (y : Block.values J)


structure Comparison where
  trade : Exchange Nat Nat
  clauses : Terms
  history : Journal
  cut : Nat
  actual : clauses.relation = .exchange
  due : ∀ i, mature trade clauses history cut i
  defaultRule : ∀ i, clauses.courtWithoutOwnPerformance i = false

def sameClaims (c : Comparison) :=
  (∀ q, pass c.trade c.clauses c.history c.cut .provider q ↔ y .reciprocal q) ∧
  ∀ q, ¬ pass c.trade c.clauses c.history c.cut .customer q

def ten (c : Comparison) :=
  delivered c.trade c.history c.cut = paid c.trade c.history c.cut + 10

theorem sameClaims_iff (h : Block.solved T BookReadings.sarbash J (exchangeSource returned) y)
    (c : Comparison) : sameClaims y c ↔ ten c := by
  have law (q : Nat) : y .reciprocal q ↔ 0 < q ∧ q ≤ 10 :=
    (exchange_read returned T BookReadings.sarbash y (by decide) h).1 q
  have prov := fun q => provider c.trade c.clauses c.history c.cut q c.actual
    (c.due _) (c.defaultRule _)
  have cust := fun q => customer c.trade c.clauses c.history c.cut q c.actual
    (c.due _) (c.defaultRule _)
  unfold sameClaims ten
  constructor
  · intro test
    have low := (prov 10).mp ((test.1 10).mpr ((law 10).mpr (by decide)))
    have bound : ¬ (0 < 11 ∧ paid c.trade c.history c.cut + 11 ≤ delivered c.trade c.history c.cut) := by
      intro z
      have := (law 11).mp ((test.1 11).mp ((prov 11).mpr z))
      omega
    omega
  intro eq
  constructor
  · intro q
    rw [prov,law,eq]
    omega
  intro q
  rw [cust,eq]
  intro x
  have := Nat.le_trans (Nat.le_add_right _ _) x.2
  omega

structure Withdrawal where
  c : Comparison
  d : Declaration
  refused : d.measure = .refuse
  amount : Nat
  effectAtCut : exercised c.trade c.clauses c.history .customer d.measure d.risk d.delivered
    d.qty c.cut = .ok amount

def stable (w : Withdrawal) :=
  ∀ q, checked w.c.trade w.c.clauses w.c.history w.c.cut w.d q ↔ y .reciprocal q

def coherent (w : Withdrawal) :=
  ten w.c ∧ compatibleCut w.c.trade w.c.history w.c.cut w.amount

theorem stable_iff (h : Block.solved T BookReadings.sarbash J (exchangeSource returned) y)
    (w : Withdrawal) : stable y w ↔ coherent w := by
  let c := w.c
  have eq := checked_iff c.trade c.clauses c.history c.cut w.d c.actual (c.due _)
    (c.defaultRule _) w.refused w.amount w.effectAtCut
  have pos := (restored_later y h).1
  constructor
  · intro test
    obtain ⟨ok,p⟩ := (eq 10).mp ((test 10).mpr pos)
    refine ⟨(sameClaims_iff y h c).mp ⟨?_,?_⟩,ok⟩
    · intro q
      rw [← test q,eq q]
      exact (and_iff_right ok).symm
    intro q r
    exact exclusive c.trade c.clauses c.history c.cut c.actual c.due c.defaultRule 10 q ⟨p,r⟩
  rintro ⟨e,ok⟩ q
  exact (eq q).trans ((and_iff_right ok).trans (((sameClaims_iff y h c).mpr e).1 q))

end Obligations.Audit.BookSynallagma
