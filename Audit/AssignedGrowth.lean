import Audit.BookGrowth
import Audit.ChainBook
import Audit.AssignedCoverage

namespace Obligations.Audit.AssignedGrowth
open AssignedExecution AssignedCoverage ConfirmedCoverage CoverageMultiplicity BookGrowth
open ClaimTransfer
open Surety (Moment)
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

def gain (d : Discharge.Duty String P) (c : Delay.Case String P) :=
  added (face a) (closed d.case a.cut a.cut) (closed c a.cut a.knownThrough)

theorem increment (date : AssignedBar.delivered a) (valid : shared a o)
    (n : Nat) (read : priceRead a o = .ok n) (c : Delay.Case String P)
    (hist : history a o = .ok c) :
    ∃ d, restored a d ∧ n + gain a d c + net (face a) (closed d.case a.cut a.cut) = face a := by
  obtain ⟨w,h,_,size,bal⟩ := observed a o date valid n read
  have eqHist := Except.ok.inj (h.symm.trans hist)
  subst c
  obtain ⟨_,d,⟨g,snap⟩,fr,_⟩ := valid
  refine ⟨d,⟨g,snap⟩,?_⟩
  obtain ⟨ends,eq⟩ := Denominated.snapshot_line _ _ _ _ snap
  subst d
  let line := a.history.price.line a.cut ends
  have rows : o.ledger.book.duties = line :: (a.history.other.throughDate a.knownThrough).duties := by
    rw [fr.2,date.2]
    simp [book,Discharge.Book.throughDate,line,Denominated.line,Moment.before]
  unfold priceRead Setoff.Result.remaining at read
  rw [fr.1] at read
  obtain ⟨e,_,_,found,_⟩ := BookCoverage.read _ _ _ _ _ read
  have same := BookCoverage.head o.ledger.book line _ e rows found
  subst e
  have keep := preserve o.ledger.book (target a) line a.cut a.knownThrough w found h
  have keep' : ∀ p ∈ closed line.case a.cut a.cut, p ∈ closed w a.cut a.knownThrough := by
    rw [date.2] at keep ⊢
    exact keep
  have increase := count (face a) _ _ keep'
  unfold BookCoverage.ended Delay.Case.whole at bal
  rw [size] at bal
  change n + net (face a) (closed w a.cut a.knownThrough) = face a at bal
  rw [increase] at bal
  unfold gain
  rw [Nat.add_assoc,Nat.add_comm (added _ _ _)]
  exact bal

theorem baseline (date : AssignedBar.delivered a)
    (valid : shared a o) (d : Discharge.Duty String P) (snap : restored a d) :
    net (face a) (closed d.case a.cut a.cut) = prior a o := by
  obtain ⟨state,actual,eq,_⟩ := account a o date valid
  obtain ⟨g,h⟩ := snap
  obtain ⟨xs,obs,cov⟩ := ChainBalance.snapshot _ _ _ _ h
  rw [eq]
  refine cov.trans ?_
  have grant := (a.history.price.snapshot_trace _ _ _ h).1
  cases g with
  | none => exact ChainBook.unassigned _ _ _ _ grant obs actual
  | some g => exact (ChainReconciliation.shares _ _ _ _ grant xs obs actual).2.2

theorem reconcile (date : AssignedBar.delivered a)
    (valid : shared a o) (n : Nat) (read : priceRead a o = .ok n)
    (c : Delay.Case String P) (hist : history a o = .ok c) :
    ∃ d, restored a d ∧ n + gain a d c = o.retained + o.holderBefore ∧
      (n = o.retained + o.holderRemaining ↔ gain a d c = o.applied) ∧
      (n < o.retained + o.holderRemaining ↔ o.applied < gain a d c) ∧
      (o.retained + o.holderRemaining < n ↔ gain a d c < o.applied) := by
  obtain ⟨d,snap,bal⟩ := increment a o date valid n read c hist
  rw [baseline a o date valid d snap] at bal
  obtain ⟨_,_,_,sum⟩ := account a o date valid
  have shares := AssignedSetoff.sharesAfterSetoff o
  exact ⟨d,snap,by omega,by omega,by omega,by omega⟩

end Obligations.Audit.AssignedGrowth
