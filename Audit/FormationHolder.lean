import Audit.FormationPortfolio

namespace Obligations.Audit.FormationTransfer
open Formation FormationClaims CreditMoneyCatalog CreditMoneyLife
open Surety (Moment)
variable {P : Type} [DecidableEq P]

/-- Если обе строки относятся к одному лицу, у него одно требование. -/
def amount (o : Origin P) (x : Split P) (p : P) :=
  (if p = x.holder then x.share else 0) +
  (if p = o.target.creditor then x.retained else 0)

def reply (o : Origin P) (x : Split P) (d : P → Defence) (q : Question P) :=
  accepts {o.target with creditor := q.claimant} (amount o x q.claimant) (d q.claimant) q

theorem bounded (o : Origin P) (x : Split P) (p q : P) (ne : p ≠ q) :
    amount o x p + amount o x q ≤ x.share + x.retained := by
  unfold amount
  have exclusive (z : P) (a : p = z) (b : q = z) := ne (a.trans b.symm)
  repeat' split
  all_goals first | omega | exact False.elim (exclusive x.holder (by assumption) (by assumption)) | exact False.elim (exclusive o.target.creditor (by assumption) (by assumption))

theorem previous (o : Origin P) (x : Split P) (d : P → Defence)
    (changed : o.target.creditor ≠ x.holder) (all : x.retained = 0)
    (q : Question P) (old : q.claimant = o.target.creditor) :
    ¬ reply o x d q := by
  simp [reply,accepts,amount,old,changed,all]

theorem same (o : Origin P) (x : Split P) (d : P → Defence)
    (before : x.holder = o.target.creditor) (q : Question P) :
    reply o x d q ↔ accepts o.target (x.share + x.retained) (d o.target.creditor) q := by
  by_cases e : q.claimant = o.target.creditor
  · simp [reply,accepts,amount,before,e]
  simp [reply,accepts,amount,before,e]

theorem unique (o : Origin P) (u : TermsFor P) (t : Moment) {n m : Nat} {x y : Split P}
    (h : agrees o u t n x) (g : agrees o u t m y) :
    x = y ∧ n = m := by
  have eq := Option.some.inj (h.1.symm.trans g.1)
  subst y
  exact ⟨rfl,h.2.1.symm.trans g.2.1⟩

theorem twoClaims (o : Origin P) (u : TermsFor P) (t : Moment) (n : Nat) (x : Split P)
    (h : agrees o u t n x) (d : P → Defence) (a b : Question P)
    (ha : reply o x d a) (hb : reply o x d b) (ne : a.claimant ≠ b.claimant) :
    ∃ i j : Nat, a.requested = .perform i ∧ b.requested = .perform j ∧
      0 < i ∧ 0 < j ∧ i + j ≤ n := by
  exact ⟨_,_,ha.2.2.2.1,hb.2.2.2.1,Nat.pos_of_ne_zero ha.1,Nat.pos_of_ne_zero hb.1,
    h.2.1 ▸ bounded o x _ _ ne⟩

theorem eachDate (os : FormationCheck.Sources P) (xs : List (Slice P))
    (out : CreditMoneyLifeSeries.Results xs) (l : Link P) (h : linked os xs out l) :
    ∃ mem : l.origin.target ∈ keys xs,
      ∀ v r, State.live v r ∈ out ⟨l.origin.target,mem⟩ →
        ∃ x, agrees l.origin l.terms v.frame.time (r ()).due x ∧
          (∀ y m, agrees l.origin l.terms v.frame.time m y → y = x ∧ m = (r ()).due) ∧
          ∀ p q, p ≠ q → amount l.origin x p + amount l.origin x q ≤ (r ()).due := by
  obtain ⟨m,_,all⟩ := h
  refine ⟨m,?_⟩
  intro v r live
  obtain ⟨_,_,x,hx⟩ := all v r live
  exact ⟨x,hx,fun _ _ g => unique _ _ _ g hx,fun p q ne => Nat.le_trans (bounded l.origin x p q ne) (Nat.le_of_eq hx.2.1)⟩

end Obligations.Audit.FormationTransfer
