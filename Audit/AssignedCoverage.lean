import Audit.AssignedExecution
import Audit.BookCoverage

namespace Obligations.Audit.AssignedCoverage
open ClaimTransfer AssignedSetoff AssignedBar AssignedExecution ConfirmedCoverage BookCoverage
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : Input P I) (o : AssignedSetoff.Result P)

def face := a.history.price.chain.base.claim.quantity
def prior := face a - (o.retained + o.holderBefore)
def target := a.history.price.price.target
def priceRead := o.ledger.remaining (target a) a.cut
def history := o.ledger.book.history (target a) a.cut a.knownThrough

theorem account (date : delivered a) (valid : shared a o) :
    ∃ state, a.history.price.chain.atTime a.cut = .ok state ∧
      prior a o = state.account.discharged ∧
      o.retained + o.holderRemaining + o.applied + prior a o = face a := by
  have run := (AssignedExecution.exact a o date).mp valid
  obtain ⟨cut,state,arrival,observed,_,_,_,_,_,kept,before⟩ :=
    assessed_on a.history.price a.history.other a.history.basis a.history.notice a.reading.1
      a.history.awareness a.reading.2 o run
  have eq := Option.some.inj (arrival.symm.trans date.1)
  subst cut
  have bal : state.account.remaining + state.account.discharged = face a := state.account.balanced
  have le := state.account.withinRemaining
  have sum := sharesAfterSetoff o
  change o.holderBefore = state.account.remaining - state.account.retained at before
  unfold prior
  exact ⟨state,observed,by omega,by omega⟩

private theorem opened (s : Series String P I) (cut : Moment) (state)
    (ok : s.atTime cut = .ok state) : cut.before s.base.opening = false := by
  cases h : cut.before s.base.opening with
  | false => rfl
  | true =>
    have fail : s.movesThrough cut = .error .chronology := by
      unfold Series.movesThrough
      simp only [h,Bool.true_or,if_true]
      rfl
    simp [Series.atTime,fail,bind,Except.bind] at ok

theorem observed (date : delivered a) (valid : shared a o) (n : Nat)
    (readPrice : priceRead a o = .ok n) :
    ∃ c, history a o = .ok c ∧ Plain c a.cut ∧ c.schedule.units = face a ∧
      n + ended c a.cut a.knownThrough = face a := by
  obtain ⟨state,actual,_⟩ := account a o date valid
  have start := opened _ _ _ actual
  obtain ⟨_,d,⟨g,snap⟩,fr,_⟩ := valid
  obtain ⟨ends,eq⟩ := Denominated.snapshot_line _ _ _ _ snap
  subst d
  let line := a.history.price.line a.cut ends
  have rows : o.ledger.book.duties = line :: (a.history.other.throughDate a.knownThrough).duties := by
    rw [fr.2,date.2]
    simp [book,Discharge.Book.throughDate,line,Denominated.line,Moment.before]
  unfold priceRead Setoff.Result.remaining at readPrice
  rw [fr.1] at readPrice
  obtain ⟨e,c,v,f,h,_,_⟩ := BookCoverage.read _ _ _ _ _ readPrice
  have same := BookCoverage.head o.ledger.book line _ e rows f
  subst e
  have plain : Plain line.case a.cut := ⟨rfl,rfl,rfl,by
    change (!a.cut.before a.history.price.chain.base.opening) = true
    simp [start]⟩
  have clock : a.knownThrough.before a.cut = false := by rw [date.2]; simp [Moment.before]
  have frame := (o.ledger.book.history_preserves_facts _ line _ _ c f h).2
  exact ⟨c,h,by rw [frame]; exact plain,by rw [frame]; rfl,
    BookCoverage.balance _ _ _ _ _ _ _ clock plain f h readPrice⟩

theorem reconcile (date : delivered a) (valid : shared a o) (n : Nat)
    (readPrice : priceRead a o = .ok n) (c : Delay.Case String P) (h : history a o = .ok c) :
    n = o.retained + o.holderRemaining ↔ ended c a.cut a.knownThrough = prior a o + o.applied := by
  obtain ⟨_,_,_,bal⟩ := account a o date valid
  obtain ⟨w,ok,_,_,total⟩ := observed a o date valid n readPrice
  have eq := Except.ok.inj (ok.symm.trans h)
  subst w
  omega

end Obligations.Audit.AssignedCoverage
