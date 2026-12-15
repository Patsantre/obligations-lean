import Audit.AssignedReconciliation

namespace Obligations.Audit.AssignedSlices
open Subsidiary (Portion)
open PortionPartitionConsistency ConfirmedCoverage AssignedCoverage AssignedExecution
open Surety (Moment)

private theorem add (f : Nat → Nat) (lo m n : Nat) :
    unitSum f lo (m+n) = unitSum f lo m + unitSum f (lo+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change unitSum f lo ((m+n)+1) = _
    simp only [unitSum,ih,Nat.add_assoc]

def rest (lo hi : Nat) (xs : List Portion) :=
  hi - lo - (Portion.mk lo hi).covered xs

theorem split (lo mid hi : Nat) (xs : List Portion) (first : lo ≤ mid) (second : mid ≤ hi) :
    rest lo hi xs = rest lo mid xs + rest mid hi xs := by
  have h : (Portion.mk lo hi).covered xs =
      (Portion.mk lo mid).covered xs + (Portion.mk mid hi).covered xs := by
    simp only [covered_exact]
    rw [show hi - lo = (mid-lo)+(hi-mid) by omega,add,Nat.add_sub_of_le first]
  have low : (Portion.mk lo mid).covered xs ≤ mid-lo := BookCoverage.covered_le _ _
  have high : (Portion.mk mid hi).covered xs ≤ hi-mid := BookCoverage.covered_le _ _
  unfold rest
  omega

variable {K P I : Type} [DecidableEq K] [DecidableEq P] [DecidableEq I]

theorem part (b : Discharge.Book K P) (k : Discharge.Target K P) (cut seen : Moment)
    (c : Delay.Case K P) (h : b.history k cut seen = .ok c)
    (plain : Plain c cut) (clock : seen.before cut = false)
    (lo hi n : Nat) (ok : b.remaining k cut seen (.part ⟨lo,hi⟩) = .ok n) :
    n = rest lo hi (closed c cut seen) := by
  cases f : b.findDuty k with
  | error => simp [Discharge.Book.remaining,f,bind,Except.bind] at ok
  | ok d =>
    have frame := (b.history_preserves_facts k d cut seen c f h).2
    have complete : c.schedule.completeThrough.before cut = false := by rw [frame]; simp [Moment.before]
    have same : c.schedule.units = d.case.schedule.units := by rw [frame]
    let p : Portion := ⟨lo,hi⟩
    cases e : d.range (.part p) with
    | error =>
      change b.remaining k cut seen (.part p) = .ok n at ok
      simp [Discharge.Book.remaining,f,h,e,bind,Except.bind] at ok
    | ok q =>
      have bounds : q = p ∧ lo ≤ hi ∧ hi ≤ c.schedule.units := by
        simp only [Discharge.Duty.range] at e
        split at e
        · contradiction
        · rename_i valid
          simp [p,Delay.Case.whole] at valid
          exact ⟨(Except.ok.inj e).symm,valid.1.1,same.symm ▸ valid.1.2⟩
      obtain ⟨rfl,low,high⟩ := bounds
      cases pos : c.position p cut seen with
      | error => simp [Discharge.Book.remaining,f,h,e,pos,bind,Except.bind] at ok
      | ok v =>
        simp [Discharge.Book.remaining,f,h,e,pos,bind,Except.bind,pure,Except.pure] at ok
        exact ok.symm.trans (amount c cut seen plain p v clock complete low high pos)

variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

def slice (lo hi : Nat) := o.ledger.remaining (target a) a.cut (.part ⟨lo,hi⟩)

theorem parts (date : AssignedBar.delivered a) (valid : shared a o)
    (lo hi n earlier buyer seller : Nat) (low : lo ≤ hi) (high : hi ≤ face a)
    (full : priceRead a o = .ok n) (pre : slice a o 0 lo = .ok earlier)
    (held : slice a o lo hi = .ok buyer) (kept : slice a o hi (face a) = .ok seller) :
    n = earlier + buyer + seller := by
  obtain ⟨c,h,plain,units,bal⟩ := observed a o date valid n full
  have total : n = rest 0 (face a) (closed c a.cut a.knownThrough) := by
    unfold BookCoverage.ended Delay.Case.whole at bal
    rw [units] at bal
    unfold rest
    omega
  obtain ⟨_,_,_,fr,_⟩ := valid
  have calcPart (l r v : Nat) (ok : slice a o l r = .ok v) :
      v = rest l r (closed c a.cut a.knownThrough) := by
    unfold slice Setoff.Result.remaining at ok
    rw [fr.1] at ok
    exact part _ _ _ _ _ h plain (by rw [date.2]; simp [Moment.before]) l r v ok
  rw [total,split 0 hi _ _ (Nat.zero_le _) high,split 0 lo hi _ (Nat.zero_le _) low,
    calcPart _ _ _ pre,calcPart _ _ _ held,calcPart _ _ _ kept]

structure Statement where
  range : Portion
  total : Nat
  before : Nat
  holder : Nat
  retained : Nat
  deriving DecidableEq

def range (g : Option ClaimTransfer.GrantedPart) : Portion :=
  match g with
  | none => ⟨0,face a⟩
  | some transfer => transfer.part

noncomputable def read : Except AssignedSetoff.Issue Statement := do
  let (g,_) ← (a.history.price.snapshot a.cut).mapError AssignedSetoff.Issue.transfer
  let p := range a g
  let total ← (priceRead a o).mapError AssignedSetoff.Issue.history
  let before ← (slice a o 0 p.lo).mapError AssignedSetoff.Issue.history
  let holder ← (slice a o p.lo p.hi).mapError AssignedSetoff.Issue.history
  let retained ← (slice a o p.hi (face a)).mapError AssignedSetoff.Issue.history
  return ⟨p,total,before,holder,retained⟩

private theorem ordered (l r n : Nat) (ok : slice a o l r = .ok n) : l ≤ r := by
  apply Nat.le_of_not_gt
  intro bad
  unfold slice Setoff.Result.remaining Discharge.Book.remaining at ok
  cases f : o.ledger.book.findDuty (target a) <;>
    cases h : o.ledger.book.history (target a) a.cut o.ledger.asOf <;>
    simp [f,h,Discharge.Duty.range,bad,bind,Except.bind] at ok

theorem statement (date : AssignedBar.delivered a) (valid : shared a o)
    (s : Statement) (ok : read a o = .ok s) :
    (∃ g d, a.history.price.snapshot a.cut = .ok (g,d) ∧ s.range = range a g) ∧
    priceRead a o = .ok s.total ∧ s.total = s.before + s.holder + s.retained := by
  unfold read at ok
  cases snap : a.history.price.snapshot a.cut with
  | error => simp [snap,bind,Except.bind,Except.mapError] at ok
  | ok pair =>
    obtain ⟨g,d⟩ := pair
    let p := range a g
    cases t : priceRead a o with
    | error => simp [snap,t,bind,Except.bind,Except.mapError] at ok
    | ok total =>
      cases u : slice a o 0 p.lo with
      | error => simp [snap,t,u,bind,Except.bind,Except.mapError] at ok
      | ok before =>
        cases v : slice a o p.lo p.hi with
        | error => simp [snap,t,u,v,bind,Except.bind,Except.mapError] at ok
        | ok holder =>
          cases w : slice a o p.hi (face a) with
          | error => simp [snap,t,u,v,w,bind,Except.bind,Except.mapError] at ok
          | ok retained =>
            simp [snap,t,u,v,w,bind,Except.bind,Except.mapError,pure,Except.pure] at ok
            subst s
            exact ⟨⟨g,d,rfl,rfl⟩,rfl,parts a o date valid p.lo p.hi total before holder retained
              (ordered _ _ _ _ _ v) (ordered _ _ _ _ _ w) t u v w⟩

end Obligations.Audit.AssignedSlices
