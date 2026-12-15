import Audit.BookJointRecordsUnits
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {h : Dossier} {c : Context} {u v : Outcome}
variable {bad qs : List Record} {a b d : Record}

variable {w : Outcome}

theorem between (p : possible h c u) (q : possible h c v) (r : possible h c w)
    (m : common h u) (n : common h v) (k : common h w)
    (lo : v.answer.result.posted.first ≤ u.answer.result.posted.first)
    (hi : u.answer.result.posted.first ≤ w.answer.result.posted.first) (j : Field) :
    let x := amount v.answer.result j
    let y := amount u.answer.result j
    let z := amount w.answer.result j
    (x ≤ y ∧ y ≤ z) ∨ (z ≤ y ∧ y ≤ x) := by
  obtain ⟨sx,dx⟩ := parts q n
  obtain ⟨sy,dy⟩ := parts p m
  obtain ⟨sz,dz⟩ := parts r k
  have left := phaseEq q p
  have right := phaseEq r p
  have second : w.answer.result.posted.second ≤ u.answer.result.posted.second ∧
      u.answer.result.posted.second ≤ v.answer.result.posted.second := by omega
  cases j with
  | postedPrice => exact Or.inl ⟨lo,hi⟩
  | postedLoss => exact Or.inr second
  | total =>
    have x := (balance105 _ _ _ q.1).2
    have y := (balance105 _ _ _ p.1).2
    have z := (balance105 _ _ _ r.1).2
    unfold common at m n k
    simp [amount,x,y,z,m,n,k,left,right]
  | price | loss =>
    by_cases back : u.answer.result.phase = .returned <;>
      simp [amount,dx,dy,dz,rest,BookLodgeTrace.credited,left,right,back] <;> omega

theorem noMiddleMoney (ma : a ∈ bad) (mb : b ∈ bad)
    (sa : moneySide a = true) (sb : moneySide b = true)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (x : exceptOne h c bad a u) (y : exceptOne h c bad b v) (z : exceptOne h c bad d w)
    (m : common h u) (n : common h v) (k : common h w)
    (lo : v.answer.result.posted.first ≤ u.answer.result.posted.first)
    (hi : u.answer.result.posted.first ≤ w.answer.result.posted.first) : False := by
  have l := y.2.1 a ma ab
  have r := z.2.1 a ma ad
  apply x.2.2
  cases a with
  | order o =>
    have e : tiedOrder v = tiedOrder w := by
      simp only [accepts,decide_eq_true_eq] at l r
      exact l.trans r.symm
    exact False.elim (y.2.2 ((costEq y.1 z.1 n k e sb).trans (z.2.1 b mb bd)))
  | phase s =>
    simpa only [accepts,phaseEq x.1 y.1] using l
  | band j low high den =>
    have order := between x.1 y.1 z.1 m n k lo hi j
    unfold common at m n k
    simp only [accepts,inside,decide_eq_true_eq,m,n,k] at l r ⊢
    refine ⟨l.1,?_⟩
    rcases order with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨Nat.le_trans l.2.1 (Nat.mul_le_mul_left den a),
        Nat.le_trans (Nat.mul_le_mul_left den b) r.2.2⟩
    exact ⟨Nat.le_trans r.2.1 (Nat.mul_le_mul_left den a),
      Nat.le_trans (Nat.mul_le_mul_left den b) l.2.2⟩
  | _ => contradiction

theorem Conflict.twoMoney (g : Conflict h c bad)
    (ma : a ∈ bad) (mb : b ∈ bad) (md : d ∈ bad)
    (ia : moneySide a = true) (ib : moneySide b = true) (id : moneySide d = true)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : False := by
  obtain ⟨u,x,m⟩ := g.commonOmit ma
  obtain ⟨v,y,n⟩ := g.commonOmit mb
  obtain ⟨w,z,k⟩ := g.commonOmit md
  have a1 := noMiddleMoney ma mb ia ib ab ad bd x y z m n k
  have a2 := noMiddleMoney ma md ia id ad ab bd.symm x z y m k n
  have b1 := noMiddleMoney mb ma ib ia ab.symm bd ad y x z n m k
  have b2 := noMiddleMoney mb md ib id bd ab.symm ad.symm y z x n k m
  have d1 := noMiddleMoney md ma id ia ad.symm bd.symm ab z x y k m n
  have d2 := noMiddleMoney md mb id ib bd.symm ad.symm ab.symm z y x k n m
  rcases Nat.le_total u.answer.result.posted.first v.answer.result.posted.first with e|e
  · rcases Nat.le_total v.answer.result.posted.first w.answer.result.posted.first with f|f
    · exact b1 e f
    rcases Nat.le_total u.answer.result.posted.first w.answer.result.posted.first with j|j
    · exact d1 j f
    exact a2 j e
  rcases Nat.le_total u.answer.result.posted.first w.answer.result.posted.first with f|f
  · exact a1 e f
  rcases Nat.le_total v.answer.result.posted.first w.answer.result.posted.first with j|j
  · exact d2 j f
  exact b2 j e

end Obligations.Audit.BookJointRecords
