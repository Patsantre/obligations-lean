import Audit.LossBalances
import Audit.RepeatedSecurity

namespace Obligations.Audit.LossIntervals
open Consistency Composition Repeated LossBalances GuaranteeLossConsistency
open IndependentGuarantee.BeneficiaryLiability

variable {I : Type}

structure Band (p : I → Nat → Prop) (cap : Nat) where
  lo : Nat
  hi : Nat
  left : I
  right : I
  ordered : lo ≤ hi
  limited : hi ≤ cap
  lower : ∀ n, n ≤ cap → p left n → lo ≤ n
  upper : ∀ n, n ≤ cap → p right n → n ≤ hi
  fill : ∀ n, lo ≤ n → n ≤ hi → ∀ i, p i n

theorem band (p : I → Nat → Prop) (cap : Nat) (start : I)
    (convex : ∀ i, NatInterval (p i))
    (pairs : ∀ i j, ∃ n, n ≤ cap ∧ p i n ∧ p j n) : Nonempty (Band p cap) := by
  let S := fun i => {n : Nat // n ≤ cap ∧ p i n}
  have first (i) : S i :=
    ⟨(pairs i i).choose,(pairs i i).choose_spec.1,(pairs i i).choose_spec.2.1⟩
  have ends (i) : ∃ l h : S i, ∀ n : S i, l.val ≤ n.val ∧ n.val ≤ h.val := by
    obtain ⟨l,hl⟩ := minimum (fun x : S i => x.val) (first i)
    obtain ⟨h,hh⟩ := minimum (fun x : S i => cap - x.val) (first i)
    refine ⟨l,h,fun n => ⟨hl n,?_⟩⟩
    have := hh n
    have := n.property.1
    omega
  let l := fun i => (ends i).choose
  let h := fun i => (ends i).choose_spec.choose
  have bounds (i) (n : S i) : (l i).val ≤ n.val ∧ n.val ≤ (h i).val :=
    (ends i).choose_spec.choose_spec n
  obtain ⟨a,ma⟩ := minimum (fun i => cap - (l i).val) start
  obtain ⟨b,mb⟩ := minimum (fun i => (h i).val) start
  obtain ⟨n,lim,u,v⟩ := pairs a b
  refine ⟨⟨(l a).val,(h b).val,a,b,
    Nat.le_trans (bounds a ⟨n,lim,u⟩).1 (bounds b ⟨n,lim,v⟩).2,
    (h b).property.1,fun k hk g => (bounds a ⟨k,hk,g⟩).1,
    fun k hk g => (bounds b ⟨k,hk,g⟩).2,?_⟩⟩
  intro k low high i
  refine convex i _ _ _ ?_ (Nat.le_trans high (mb i)) (l i).property.2 (h i).property.2
  have := ma i
  have := (l i).property.1
  omega

def fits (p : I → Payee → Nat → Prop) (i : I) (x : Shares) :=
  p i .bank x.bank ∧ p i .principal x.principal ∧ p i .surety x.surety

theorem together (a : Assessment GuaranteeLossConsistency.History Unit)
    (p : I → Payee → Nat → Prop) (start : I)
    (convex : ∀ i r, NatInterval (p i r))
    (test : Triples (fun i x => model.possible a x ∧ fits p i x)) :
    ∃ x, model.possible a x ∧ ∀ i, fits p i x := by
  by_cases proof : ∃ x, a.history.established = some x
  · obtain ⟨x,h⟩ := proof
    obtain ⟨v,⟨ok,_⟩,_⟩ := test.pairs start start
    refine ⟨x,(ok.2 x h).symm ▸ ok,?_⟩
    intro i
    obtain ⟨y,⟨w,f⟩,_⟩ := test.pairs i i
    exact (w.2 x h).symm ▸ f
  obtain ⟨b⟩ := band (fun i => p i .bank) a.history.pockets.bank start
    (fun i => convex i _) (by
      intro i j
      obtain ⟨x,⟨w,l⟩,_,r⟩ := test.pairs i j
      exact ⟨x.bank,w.1.2.1,l.1,r.1⟩)
  obtain ⟨d⟩ := band (fun i => p i .principal) a.history.pockets.principal start
    (fun i => convex i _) (by
      intro i j
      obtain ⟨x,⟨w,l⟩,_,r⟩ := test.pairs i j
      exact ⟨x.principal,w.1.2.2.1,l.2.1,r.2.1⟩)
  obtain ⟨s⟩ := band (fun i => p i .surety) a.history.pockets.surety start
    (fun i => convex i _) (by
      intro i j
      obtain ⟨x,⟨w,l⟩,_,r⟩ := test.pairs i j
      exact ⟨x.surety,w.1.2.2.2,l.2.2,r.2.2⟩)
  have low : b.lo + d.lo + s.lo ≤ a.history.loss := by
    obtain ⟨x,⟨w,l⟩,⟨_,m⟩,_,r⟩ := test b.left d.left s.left
    rw [← w.1.1]
    exact Nat.add_le_add (Nat.add_le_add (b.lower _ w.1.2.1 l.1)
      (d.lower _ w.1.2.2.1 m.2.1)) (s.lower _ w.1.2.2.2 r.2.2)
  have high : a.history.loss ≤ b.hi + d.hi + s.hi := by
    obtain ⟨x,⟨w,l⟩,⟨_,m⟩,_,r⟩ := test b.right d.right s.right
    rw [← w.1.1]
    exact Nat.add_le_add (Nat.add_le_add (b.upper _ w.1.2.1 l.1)
      (d.upper _ w.1.2.2.1 m.2.1)) (s.upper _ w.1.2.2.2 r.2.2)
  let u := min b.hi (a.history.loss - d.lo - s.lo)
  let v := min d.hi (a.history.loss - u - s.lo)
  let z := a.history.loss - u - v
  have bo := b.ordered
  have do' := d.ordered
  have so := s.ordered
  have ub : b.lo ≤ u ∧ u ≤ b.hi := by dsimp only [u]; omega
  have vd : d.lo ≤ v ∧ v ≤ d.hi := by dsimp only [v,u]; omega
  have zs : s.lo ≤ z ∧ z ≤ s.hi ∧ u + v + z = a.history.loss := by dsimp only [z,v,u]; omega
  exact ⟨⟨u,v,z⟩,⟨⟨zs.2.2,Nat.le_trans ub.2 b.limited,Nat.le_trans vd.2 d.limited,
    Nat.le_trans zs.2.1 s.limited⟩,fun x h => False.elim (proof ⟨x,h⟩)⟩,
    fun i => ⟨b.fill _ ub.1 ub.2 i,d.fill _ vd.1 vd.2 i,s.fill _ zs.1 zs.2.1 i⟩⟩

end Obligations.Audit.LossIntervals
