import Audit.AssignedCoverage
import Audit.CoverageMultiplicity

namespace Obligations.Audit.AssignedReconciliation
open AssignedExecution AssignedCoverage ConfirmedCoverage CoverageMultiplicity
variable {P I : Type} [DecidableEq P] [DecidableEq I]
variable (a : AssignedBar.Input P I) (o : AssignedSetoff.Result P)

structure Report where
  original : Nat
  priorPaidOrEnded : Nat
  setoff : Nat
  sumOfShares : Nat
  fromBook : Nat
  grossEnds : Nat
  distinctEnds : Nat
  deriving DecidableEq

def Report.overlap (r : Report) := r.grossEnds - r.distinctEnds
def Report.expected (r : Report) := r.priorPaidOrEnded + r.setoff

def report (n : Nat) (c : Delay.Case String P) : Report :=
  let xs := closed c a.cut a.knownThrough
  ⟨face a,prior a o,o.applied,o.retained + o.holderRemaining,n,gross (face a) xs,net (face a) xs⟩

/-- Отдельная сверка без отбрасывания расхождений. Ошибки чтения сохраняются. -/
noncomputable def inspect : Except (Damages.Issue String) Report := do
  let n ← priceRead a o
  let c ← history a o
  return report a o n c

variable (date : AssignedBar.delivered a) (valid : shared a o)
variable (r : Report)

theorem read_iff :
    inspect a o = .ok r ↔ ∃ n c, priceRead a o = .ok n ∧ history a o = .ok c ∧ report a o n c = r := by
  unfold inspect
  cases priceRead a o <;> cases history a o <;> simp [bind,Except.bind,pure,Except.pure]

theorem available (n : Nat) (read : priceRead a o = .ok n) :
    ∃ r, inspect a o = .ok r ∧ r.fromBook = n := by
  obtain ⟨c,h,_⟩ := observed a o date valid n read
  exact ⟨_,(read_iff ..).mpr ⟨n,c,read,h,rfl⟩,rfl⟩

theorem balances (check : inspect a o = .ok r) :
    r.fromBook + r.distinctEnds = r.original ∧
    r.sumOfShares + r.expected = r.original ∧
    r.grossEnds = r.distinctEnds + r.overlap := by
  obtain ⟨n,c,read,h,rfl⟩ := (read_iff ..).mp check
  obtain ⟨_,_,_,sum⟩ := account a o date valid
  obtain ⟨w,ok,_,units,total⟩ := observed a o date valid n read
  have eq := Except.ok.inj (ok.symm.trans h)
  subst w
  refine ⟨?_,?_,gross_eq _ _⟩
  · unfold BookCoverage.ended Delay.Case.whole at total
    rw [units] at total
    exact total
  · change o.retained + o.holderRemaining + (prior a o + o.applied) = face a
    omega

theorem exact (check : inspect a o = .ok r) :
    (r.fromBook = r.sumOfShares ↔ r.grossEnds = r.expected + r.overlap) ∧
    (r.fromBook > r.sumOfShares ↔ r.grossEnds < r.expected + r.overlap) ∧
    (r.fromBook < r.sumOfShares ↔ r.grossEnds > r.expected + r.overlap) := by
  obtain ⟨b,s,g⟩ := balances a o date valid r check
  omega

theorem no_double_count (check : inspect a o = .ok r) (sums : r.grossEnds = r.expected)
    (c : Delay.Case String P) (h : history a o = .ok c) :
    r.fromBook = r.sumOfShares + r.overlap ∧
    (r.fromBook = r.sumOfShares ↔ Once (face a) (closed c a.cut a.knownThrough)) := by
  obtain ⟨b,s,g⟩ := balances a o date valid r check
  refine ⟨by omega,?_⟩
  rw [once_iff]
  have same : r.grossEnds = gross (face a) (closed c a.cut a.knownThrough) ∧
      r.distinctEnds = net (face a) (closed c a.cut a.knownThrough) := by
    obtain ⟨n,w,_,ok,rfl⟩ := (read_iff ..).mp check
    have eq := Except.ok.inj (ok.symm.trans h)
    subst w
    exact ⟨rfl,rfl⟩
  rw [← same.1,← same.2]
  omega

end Obligations.Audit.AssignedReconciliation
