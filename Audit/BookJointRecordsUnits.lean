import Audit.BookJointRecordsCore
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

def common (h : Dossier) (u : Outcome) := u.answer.multiplier = (due h).total

theorem normalized (g : valid h c u) :
    ∃ v, possible h c v ∧ common h v ∧ ∀ q, accepts h q v = accepts h q u := by
  let m := (due h).total
  have cond := (feasible105 h.paid h.item c.part c.objected c.intact c.yes c.seq h.edit h.cash
    u.version.1 h.file u.version.2 u.answer.multiplier).mp ⟨_,_,g.2⟩
  obtain ⟨_,k,ok,live,allow,proper,o,choose,cap,_⟩ := cond
  have le : capacity (due h) o ≤ m := by
    cases o with
    | only side => cases side <;> simp [capacity,m,Amounts.total] <;> omega
    | _ => exact Nat.le_refl _
  have pos : 0 < m := Nat.lt_of_lt_of_le proper.2.1 (Nat.le_trans cap le)
  have div : factor (due h) h.file.principal o ∣ m := by
    cases o with
    | proportional =>
      change denominator m _ ∣ m
      rw [denominator,if_neg (Nat.ne_of_gt pos)]
      exact ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm⟩
    | _ => exact Nat.one_dvd _
  obtain ⟨s,r,x⟩ := (feasible105 h.paid h.item c.part c.objected c.intact c.yes c.seq h.edit h.cash
    u.version.1 h.file u.version.2 m).mpr ⟨pos,k,ok,live,allow,proper,o,choose,cap,div⟩
  let v : Outcome := ⟨u.version,⟨m,s,r⟩⟩
  have vOk : valid h c v := ⟨g.1,x⟩
  refine ⟨v,⟨vOk,linked105 _ _ _ vOk⟩,rfl,?_⟩
  obtain ⟨stage,eq⟩ := compare105 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x g.2
  have ph := congrArg Result.phase eq
  change r.phase = u.answer.result.phase at ph
  intro q
  cases q with
  | band j l z den =>
    have scale := congrArg (fun r => amount r j) eq
    simp only [changeUnits] at scale
    exact sameBand _ _ _ _ _ _ _ pos g.2.1 scale
  | _ => simp [accepts,v,stage,ph]

theorem Conflict.commonOmit (g : Conflict h c bad) (ma : a ∈ bad) :
    ∃ u, exceptOne h c bad a u ∧ common h u := by
  obtain ⟨u,p,yes,no⟩ := g.omit ma
  obtain ⟨v,x,m,eq⟩ := normalized p.1
  exact ⟨v,⟨x,fun q i j => (eq q).trans (yes q i j),fun a => no ((eq _).symm.trans a)⟩,m⟩

theorem phaseEq (p : possible h c u) (q : possible h c v) :
    u.answer.result.phase = v.answer.result.phase :=
  Option.some.inj (((balance105 _ _ _ p.1).1.2.1).symm.trans (balance105 _ _ _ q.1).1.2.1)

theorem parts (p : possible h c u) (m : common h u) :
    u.answer.result.posted.first + u.answer.result.posted.second = (due h).total * h.file.principal ∧
    u.answer.result.due = rest (units (due h).total (due h)) u.answer.result.posted u.answer.result.phase := by
  have z := ((refined105 ..).mp p.1.2).2.2.2.2.2
  rw [show u.answer.multiplier = _ from m] at z
  exact ⟨z.2.2.1.choose_spec.2.2.2.1,z.2.2.2.2.1⟩

def tiedOrder (u : Outcome) := (choose u.version.2).toOption

theorem costEq (p : possible h c u) (q : possible h c v) (m : common h u) (n : common h v)
    (e : tiedOrder u = tiedOrder v) (s : moneySide a = true) :
    accepts h a u = accepts h a v := by
  obtain ⟨o,x,_,y⟩ := p.2.2
  obtain ⟨t,z,_,w⟩ := q.2.2
  unfold tiedOrder at e
  rw [x,z] at e
  have ot : o = t := Option.some.inj e
  subst t
  have law : o.Allows (units (due h).total (due h)) ((due h).total*h.file.principal)
      u.answer.result.posted := by
    rw [← show _ = _ from m]
    exact y.1
  have other : o.Allows (units (due h).total (due h)) ((due h).total*h.file.principal)
      v.answer.result.posted := by
    rw [← show _ = _ from n]
    exact w.1
  have eq := o.shares_unique _ _ _ _ law other
  have ph := phaseEq p q
  have rem : u.answer.result.due = v.answer.result.due := by
    rw [(parts p m).2,(parts q n).2,eq,ph]
  unfold common at m n
  cases a with
  | band j l r d => cases j <;> simp [accepts,amount,m,n,eq,rem]
  | _ => simp_all only [moneySide,accepts,x,z,ph,Bool.false_eq_true]

end Obligations.Audit.BookJointRecords
