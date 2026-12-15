import Audit.BookClaimRationalCheck
namespace Obligations.Audit.BookClaimRationalJoint
open BookClaimRational BookClaimRationalOrder BookClaimRationalCheck
open BookClaimMixedJoint BookClaimMixedRun BookClaimScale
open BookClaimPortions (Case)
open BookClaimRecipients (Payee)
open BookClaimTwoJoint (actual)
open BookClaimPrecision (adjusted)
open BookClaimMixedStable (raw)
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

structure Link (d : Data) where
  file : Case
  factor : Nat
  payee : Payee
  num : Nat
  den : Nat
  bill : BookSameData.Expenses
  history : List BookShareHistory.Row
  points : List BookBeneficiary.Point
  baseline : Bool
  requests : List BookClaimFrameFamily.Request
  ok : input file factor d.a d.buyer num den bill history points baseline requests
  opening : d.b = openingAt file factor
  rows : d.rs ++ d.us = actual file payee factor

variable {d : Data} (l : Link d)
def answer (x : Bool) :=
  ∃ k z m seen, 0 < k ∧ result l.file (k*l.factor) (k*d.a) d.buyer d.n l.payee z m x seen

theorem base (k : Nat) (pos : 0 < k) :
    input l.file (k*l.factor) (k*d.a) d.buyer l.num l.den l.bill l.history l.points l.baseline l.requests := by
  obtain ⟨fam,u,v,p,c⟩ := l.ok
  obtain ⟨first,lt,r,s,eq⟩ := (BookClaimPartialJoint.share ..).mp c
  refine ⟨fam,u,v,Nat.mul_pos pos p,(BookClaimPartialJoint.share ..).mpr ?_⟩
  have face : (adjusted (k*l.factor)).balance = k*(adjusted l.factor).balance := Nat.mul_assoc ..
  rw [face]
  exact ⟨Nat.mul_pos pos first,Nat.mul_lt_mul_of_pos_left lt pos,r,s,
    by rw [Nat.mul_assoc,Nat.mul_assoc,eq]⟩

theorem translate (k z : Nat) (m : Book) :
    audit d.buyer d.n (openingAt l.file (k*l.factor)) (k*d.a) (actual l.file l.payee (k*l.factor)) z m ↔
    audit d.buyer d.n (scale k d.b) (k*d.a) ((d.rs ++ d.us).map (magnify k)) z m := by
  rw [l.opening,l.rows,raw,raw,twice,openingAt,openingAt,compose]

theorem equivalent (x : Bool) :
    answer l x ↔ ∃ t : Trial d, t.closed ↔ x = true := by
  constructor
  · rintro ⟨k,z,m,y,p,h,_,u,_⟩
    have v := (translate l k z m).mp h
    have e := d.complete k z m v
    have g : d.run k z m.ys := by unfold Data.run;rw [←e];exact v
    refine ⟨⟨k,z,m.ys,p,g⟩,?_⟩
    rw [←u]
    change ((d.outcome k z m.ys).held.first = 0 ∧ (d.outcome k z m.ys).acquired = 0) ↔ _
    have a : openingAt l.file (k*l.factor) = scale k d.b := by
      rw [l.opening,openingAt,openingAt,compose]
    have i := congrArg Book.xs e
    have j := congrArg Book.us e
    rw [a,i,j]
    exact (Nat.add_eq_zero_iff ..).symm
  rintro ⟨t,e⟩
  have v := (translate l t.k t.z (d.entry t.k t.ys)).mpr t.success
  have le : t.k*d.a ≤ (openingAt l.file (t.k*l.factor)).first := by
    have a : openingAt l.file (t.k*l.factor) = scale t.k d.b := by
      rw [l.opening,openingAt,openingAt,compose]
    rw [a]
    exact Nat.mul_le_mul_left _ d.le
  have s := (found _ _ _ _ _ _ _ _ le).mpr v
  have inp := base l t.k t.pos
  have cert := (criterion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inp).mpr ⟨s,rfl,rfl⟩
  have q := cert.2.2.1
  have a : openingAt l.file (t.k*l.factor) = scale t.k d.b := by
    rw [l.opening,openingAt,openingAt,compose]
  rw [a,Nat.add_eq_zero_iff] at q
  have eq := Bool.eq_iff_iff.mpr (e.symm.trans q)
  rw [←eq] at cert
  exact ⟨t.k,t.z,_,_,t.pos,cert⟩

theorem classify :
    ∃ a b, decideDebt d = some (a,b) ∧ (a = true ↔ answer l true) ∧ (b = false ↔ answer l false) := by
  obtain ⟨a,b,e,p,q⟩ := sound d
  refine ⟨a,b,e,?_,?_⟩
  · rw [equivalent]
    simpa using p
  rw [equivalent]
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have all : ∀ t : Trial d, t.closed := by
      intro t
      apply Classical.byContradiction
      exact fun f => no ⟨t,iff_of_false f (by decide)⟩
    have := q.mpr all
    exact Bool.false_ne_true (h.symm.trans this)
  rintro ⟨t,u⟩
  cases eq : b with
  | false => rfl
  | true => exact False.elim (Bool.false_ne_true (u.mp (q.mp eq t)))

end Obligations.Audit.BookClaimRationalJoint
