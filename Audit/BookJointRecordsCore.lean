import Audit.BookJointRecordsMix
namespace Obligations.Audit.BookJointRecords
open PaymentAllocation BookImpute BookSeller BookLodgeClaims BookLodgeScale
open BookEarlySale (Edit awardDue awardData allocation)
open PersonalLiquidationConsistency (Sequence)
open BookLodgeTrace (File Stage)
open Consistency Composition
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
variable {h : Dossier} {c : Context} {u v : Outcome}

structure Conflict (h : Dossier) (c : Context) (bad : List Record) : Prop where
  fail : ¬ feasible h c bad
  needed : ∀ q ∈ bad, ∃ u, possible h c u ∧ ∀ r ∈ bad, r ≠ q → accepts h r u = true

variable {bad : List Record} {a b d : Record}

def exceptOne (h : Dossier) (c : Context) (bad : List Record) (a : Record) (u : Outcome) :=
  possible h c u ∧ (∀ r ∈ bad, r ≠ a → accepts h r u = true) ∧ accepts h a u ≠ true

theorem Conflict.omit (g : Conflict h c bad) (m : a ∈ bad) :
    ∃ u, exceptOne h c bad a u := by
  obtain ⟨u,ok,t⟩ := g.needed a m
  refine ⟨u,ok,t,?_⟩
  intro hit
  apply g.fail
  refine ⟨u,ok,?_⟩
  intro r k
  by_cases e : r = a
  · exact e.symm ▸ hit
  exact t _ k e

theorem Conflict.singleSide (g : Conflict h c bad) (rect : rectangular h)
    (ma : a ∈ bad) (mb : b ∈ bad) (l : moneySide a = false) (r : moneySide b = true) : False := by
  obtain ⟨u,x,s⟩ := g.needed b mb
  obtain ⟨v,y,t⟩ := g.needed a ma
  apply g.fail
  refine ⟨combine u v,combine105 rect x y,?_⟩
  intro q m
  rw [combineTest]
  split
  · rename_i hit
    exact t _ m (by intro eq; subst q; simp [l] at hit)
  exact s _ m (by intro eq; subst q; contradiction)

theorem noMiddle {w : Outcome} (ma : a ∈ bad) (i : interval a = true)
    (ab : a ≠ b) (ad : a ≠ d)
    (x : exceptOne h c bad a u) (y : exceptOne h c bad b v) (z : exceptOne h c bad d w)
    (l : v.version.1 ≤ u.version.1) (r : u.version.1 ≤ w.version.1) : False :=
  x.2.2 (inside105 a i u l r (y.2.1 _ ma ab) (z.2.1 _ ma ad))

theorem Conflict.twoIntervals (g : Conflict h c bad)
    (ma : a ∈ bad) (mb : b ∈ bad) (md : d ∈ bad)
    (ia : interval a = true) (ib : interval b = true) (id : interval d = true)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) : False := by
  obtain ⟨u,x⟩ := g.omit ma
  obtain ⟨v,y⟩ := g.omit mb
  obtain ⟨w,z⟩ := g.omit md
  have a1 := noMiddle ma ia ab ad x y z
  have a2 := noMiddle ma ia ad ab x z y
  have b1 := noMiddle mb ib ab.symm bd y x z
  have b2 := noMiddle mb ib bd ab.symm y z x
  have d1 := noMiddle md id ad.symm bd.symm z x y
  have d2 := noMiddle md id bd.symm ad.symm z y x
  rcases Nat.le_total u.version.1 v.version.1 with e|e
  · rcases Nat.le_total v.version.1 w.version.1 with f|f
    · exact b1 e f
    rcases Nat.le_total u.version.1 w.version.1 with k|k
    · exact d1 k f
    exact a2 k e
  rcases Nat.le_total u.version.1 w.version.1 with f|f
  · exact a1 e f
  rcases Nat.le_total v.version.1 w.version.1 with k|k
  · exact d2 k f
  exact b2 k e

end Obligations.Audit.BookJointRecords
